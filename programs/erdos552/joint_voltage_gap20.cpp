#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <random>
#include <stdexcept>
#include <string>
#include <vector>

struct Edge {
    int u, v, shift;
};

template<int sheets, int cap>
class Quotient {
    static constexpr int n = 47;
    std::array<std::vector<int>, n> neighbors;
    std::array<std::array<int, n>, n> voltage;
    std::array<std::array<std::array<int, sheets>, n>, n> counts{};
    int offender_u{}, offender_v{}, offender_r{};

    static int loss(int count) {
        const int excess = std::max(0, count-cap);
        return excess*excess;
    }

    void change_path(int u, int v, int residue, int sign) {
        if (u > v) {
            std::swap(u,v);
            residue = 2*sheets-residue;
        }
        residue %= sheets;
        int &count = counts[u][v][residue];
        score += loss(count+sign)-loss(count);
        count += sign;
        if (sign == 1 && count > cap) {
            offender_u = u;
            offender_v = v;
            offender_r = residue;
        }
    }

public:
    int score = 0;

    Quotient() {
        for (auto &row : voltage) row.fill(-1);
    }

    bool has(int u, int v) const { return voltage[u][v] >= 0; }
    int degree(int u) const { return static_cast<int>(neighbors[u].size()); }

    Edge edge(int u, int v) const { return {u,v,voltage[u][v]}; }

    std::vector<Edge> blockers() const {
        std::vector<Edge> result;
        const int u = offender_u, v = offender_v;
        for (int w : neighbors[u])
            if (has(w,v) && (voltage[u][w]+voltage[w][v])%sheets == offender_r) {
                result.push_back(edge(u,w));
                result.push_back(edge(w,v));
            }
        return result;
    }

    void change(Edge edge, int sign) {
        const auto [u,v,r] = edge;
        if (sign < 0) {
            auto erase = [](auto &row, int w) {
                auto at = std::find(row.begin(),row.end(),w);
                *at = row.back();
                row.pop_back();
            };
            erase(neighbors[u],v);
            erase(neighbors[v],u);
            voltage[u][v] = voltage[v][u] = -1;
        }
        for (int w : neighbors[u]) change_path(w,v,voltage[w][u]+r,sign);
        for (int w : neighbors[v]) change_path(u,w,r+voltage[v][w],sign);
        if (sign > 0) {
            neighbors[u].push_back(v);
            neighbors[v].push_back(u);
            voltage[u][v] = r;
            voltage[v][u] = (sheets-r)%sheets;
        }
    }

    void verify() const {
        int total = 0;
        for (int u = 0; u < n; ++u) for (int v = u+1; v < n; ++v) {
            std::array<int,sheets> expected{};
            for (int w = 0; w < n; ++w)
                if (has(u,w) && has(w,v)) ++expected[(voltage[u][w]+voltage[w][v])%sheets];
            if (expected != counts[u][v]) throw std::logic_error("Path count mismatch");
            for (int count : expected) total += loss(count);
        }
        if (score != total) throw std::logic_error("Score mismatch");
    }
};

template<int sheets>
void reverse(Edge &e) {
    std::swap(e.u,e.v);
    e.shift = (sheets-e.shift)%sheets;
}

template<int sheets>
void checkpoint(const std::string &path, std::vector<Edge> edges) {
    for (auto &e : edges) if (e.u > e.v) reverse<sheets>(e);
    std::sort(edges.begin(),edges.end(),[](Edge a, Edge b) {
        return std::pair(a.u,a.v) < std::pair(b.u,b.v);
    });
    std::ofstream out(path+".tmp");
    for (auto [u,v,r] : edges) out << u << '\t' << v << '\t' << r << '\n';
    out.close();
    if (!out) throw std::runtime_error("Cannot save " + path);
    std::filesystem::rename(path+".tmp",path);
}

template<int sheets, int cap>
std::vector<Edge> load(const std::string &input, Quotient<sheets,cap> &graph, std::mt19937_64 &rng) {
    constexpr int n = 47;
    std::ifstream in(input);
    if (!in) throw std::runtime_error("Cannot read " + input);
    std::vector<Edge> edges;
    bool labeled = std::filesystem::path(input).extension() == ".tsv";
    for (int u, v, r; in >> u >> v;) {
        if (labeled) {
            if (!(in >> r)) throw std::runtime_error("Missing voltage");
        } else {
            r = rng()%sheets;
        }
        if (!(0 <= u && u < v && v < n && 0 <= r && r < sheets) || graph.has(u,v))
            throw std::runtime_error("Invalid seed edge");
        edges.push_back({u,v,r});
        graph.change(edges.back(),1);
    }
    return edges;
}

template<int sheets, int cap>
int search(const std::string &input, uint64_t seed, uint64_t proposals,
           const std::string &output, double start, double end) {
    constexpr int n = 47;
    std::mt19937_64 rng(seed);
    std::uniform_real_distribution<double> unit(0,1);
    Quotient<sheets,cap> graph;
    auto edges = load(input,graph,rng);
    for (int u = 0; u < n; ++u)
        if (graph.degree(u) < 19) throw std::runtime_error("Seed degree below 19");
    graph.verify();
    int best = graph.score;
    checkpoint<sheets>(output,edges);
    std::cout << "Initial score " << best << std::endl;
    double temperature = start;
    uint64_t step = 0;
    for (; step < proposals && best; ++step) {
        if (step%2048 == 0)
            temperature = start*std::pow(end/start,double(step)/proposals);
        const auto i = rng()%edges.size(), j = rng()%edges.size();
        Edge a = edges[i], b = edges[j];
        if (rng()%2) reverse<sheets>(a);
        if (rng()%2) reverse<sheets>(b);
        const int kind = rng()%20;
        Edge c = a, d = b;
        if (kind < 7) {
            c.shift = (c.shift+1+rng()%(sheets-1))%sheets;
        } else if (kind == 7) {
            c.v = rng()%n;
            c.shift = rng()%sheets;
            if (graph.degree(a.v) <= 19 || c.v == c.u || graph.has(c.u,c.v)) continue;
        } else {
            if (a.u == b.u || a.u == b.v || a.v == b.u || a.v == b.v ||
                graph.has(a.u,b.v) || graph.has(b.u,a.v)) continue;
            c = {a.u,b.v,static_cast<int>(rng()%sheets)};
            d = {b.u,a.v,static_cast<int>(rng()%sheets)};
        }
        const bool two = kind >= 8;
        const int old = graph.score;
        graph.change(a,-1);
        if (two) graph.change(b,-1);
        graph.change(c,1);
        if (two) graph.change(d,1);
        if (graph.score > old && unit(rng) >= std::exp((old-graph.score)/temperature)) {
            graph.change(c,-1);
            if (two) graph.change(d,-1);
            graph.change(a,1);
            if (two) graph.change(b,1);
        } else {
            edges[i] = c;
            if (two) edges[j] = d;
            if (graph.score < best) {
                best = graph.score;
                checkpoint<sheets>(output,edges);
                std::cout << "Step " << step << ": best score " << best << std::endl;
            }
        }
    }
    graph.verify();
    std::cout << "Finished " << step << " proposals: best score " << best << std::endl;
    return 0;
}

int hard_search(const std::string &input, uint64_t seed, uint64_t proposals,
                const std::string &output, double start, double end) {
    constexpr int n = 47, sheets = 3;
    std::mt19937_64 rng(seed);
    std::uniform_real_distribution<double> unit(0,1);
    Quotient<sheets,3> graph;
    auto edges = load(input,graph,rng);
    auto deficit = [&] {
        int result = 0;
        for (int u = 0; u < n; ++u) result += std::max(0,19-graph.degree(u));
        return result;
    };
    auto erase = [&](Edge edge) {
        auto at = std::find_if(edges.begin(),edges.end(),[=](Edge e) {
            return (e.u == edge.u && e.v == edge.v) || (e.u == edge.v && e.v == edge.u);
        });
        if (at == edges.end()) throw std::logic_error("Missing erased edge");
        *at = edges.back();
        edges.pop_back();
    };
    while (graph.score) {
        int best = graph.score;
        Edge removed{};
        for (Edge edge : edges) {
            graph.change(edge,-1);
            if (graph.score < best) {
                best = graph.score;
                removed = edge;
            }
            graph.change(edge,1);
        }
        if (best >= graph.score) throw std::logic_error("No improving trim");
        graph.change(removed,-1);
        erase(removed);
    }
    graph.verify();
    int current = deficit(), best = current;
    checkpoint<sheets>(output,edges);
    std::cout << "Initial codegree-three deficit " << best << std::endl;
    double temperature = start;
    uint64_t step = 0;
    for (; step < proposals && best; ++step) {
        if (step%2048 == 0)
            temperature = start*std::pow(end/start,double(step)/proposals);
        const int u = rng()%n, v = rng()%n;
        if (u == v || (graph.degree(u) >= 19 && graph.degree(v) >= 19 && rng()%4)) continue;
        const bool add = !graph.has(u,v);
        Edge e = add ? Edge{u,v,static_cast<int>(rng()%sheets)} : graph.edge(u,v);
        Edge removed{};
        bool exchanged = false;
        graph.change(e,add ? 1 : -1);
        if (add && graph.score) {
            auto blockers = graph.blockers();
            removed = blockers[rng()%blockers.size()];
            exchanged = !((removed.u == u && removed.v == v) || (removed.u == v && removed.v == u));
            if (exchanged) graph.change(removed,-1);
        }
        int next = deficit();
        if (graph.score || (next > current && unit(rng) >= std::exp((current-next)/temperature))) {
            graph.change(e,add ? -1 : 1);
            if (exchanged) graph.change(removed,1);
            continue;
        }
        if (add) {
            if (exchanged) erase(removed);
            edges.push_back(e);
        } else {
            erase(e);
        }
        current = next;
        if (current < best) {
            best = current;
            checkpoint<sheets>(output,edges);
            std::cout << "Step " << step << ": best codegree-three deficit " << best << std::endl;
        }
    }
    graph.verify();
    std::cout << "Finished " << step << " proposals: best codegree-three deficit " << best << std::endl;
    return 0;
}

int main(int argc, char **argv) {
    if (argc != 8) {
        std::cerr << "Usage: joint-voltage 3|9|3-hard seed.edges|seed.tsv RNG proposals best.tsv start-temp end-temp\n";
        return 2;
    }
    const auto random = std::stoull(argv[3]), steps = std::stoull(argv[4]);
    const double start = std::stod(argv[6]), end = std::stod(argv[7]);
    if (!steps || !(start > 0 && end > 0)) return 2;
    if (std::string(argv[1]) == "3") return search<3,3>(argv[2], random, steps, argv[5], start, end);
    if (std::string(argv[1]) == "9") return search<9,1>(argv[2], random, steps, argv[5], start, end);
    if (std::string(argv[1]) == "3-hard") return hard_search(argv[2], random, steps, argv[5], start, end);
    return 2;
}
