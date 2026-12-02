#include <algorithm>
#include <array>
#include <cmath>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <random>
#include <stdexcept>
#include <string>
#include <vector>

#ifndef GRAPH_ORDER
#define GRAPH_ORDER 185
#endif
#ifndef TARGET_DEGREE
#define TARGET_DEGREE 12
#endif

constexpr int n = GRAPH_ORDER;
constexpr int target = TARGET_DEGREE;

struct Graph {
    std::array<std::vector<int>, n> adj{};
    std::array<std::array<int, n>, n> common{};
    int deficit = target*n;
    int twice_cycles = 0;

    bool has(int u, int v) const {
        return std::find(adj[u].begin(), adj[u].end(), v) != adj[u].end();
    }

    void change(int u, int v, bool add) {
        for (auto [a, b] : {std::pair{u, v}, std::pair{v, u}}) {
            if (!add) {
                auto it = std::find(adj[a].begin(), adj[a].end(), b);
                *it = adj[a].back();
                adj[a].pop_back();
                deficit += adj[a].size() < target;
            }
            for (int w : adj[a]) {
                int x = std::min(w, b), y = std::max(w, b);
                int &c = common[x][y];
                twice_cycles += add ? c++ : - --c;
            }
        }
        if (add) {
            deficit -= (adj[u].size() < target) + (adj[v].size() < target);
            adj[u].push_back(v);
            adj[v].push_back(u);
        }
    }

    int score() const { return 3*deficit + 2*twice_cycles; }
};

using Edge = std::pair<int, int>;

bool grow(Graph &g, int a, int b, std::mt19937 &rng, std::vector<Edge> &removed) {
    std::vector<std::array<Edge, 3>> paths;
    for (int x : g.adj[a])
        for (int y : g.adj[b])
            if (g.has(x, y)) paths.push_back({Edge{a,x}, Edge{x,y}, Edge{y,b}});
    std::shuffle(paths.begin(), paths.end(), rng);
    for (const auto &path : paths) {
        if (std::any_of(path.begin(), path.end(), [&](Edge e) { return !g.has(e.first, e.second); }))
            continue;
        if (removed.size() == 4) return false;
        Edge best;
        int best_score = -1;
        for (auto [u, v] : path) {
            int score = 10*((g.adj[u].size() > target) + (g.adj[v].size() > target)) + rng()%12;
            if (score > best_score) {
                best = {u, v};
                best_score = score;
            }
        }
        g.change(best.first, best.second, false);
        removed.push_back(best);
    }
    g.change(a, b, true);
    return true;
}

void checkpoint(const Graph &g, const std::string &name) {
    {
        std::ofstream out(name + ".tmp");
        for (int i = 0; i < n; ++i)
            for (int j : g.adj[i])
                if (i < j) out << i << ' ' << j << '\n';
        out.close();
        if (!out) throw std::runtime_error("Cannot write " + name);
    }
    std::filesystem::rename(name + ".tmp", name);
}

int orbit_search(const char *seed, const char *budget, const char *path, int sheets, bool simple) {
    if (sheets < 2 || n % sheets || n / sheets < 2) return 2;
    std::mt19937 rng(std::stoul(seed));
    std::uniform_real_distribution<double> unit(0, 1);
    int steps = std::stoi(budget), best = target*n;
    Graph g;
    for (int step = 0; step < steps; ++step) {
        int a = rng() % (n/sheets), b = rng() % (n/sheets), shift = rng() % sheets;
        if (a == b) continue;
        if (a > b) std::swap(a, b);
        auto toggle = [&](int u, int v, int s, bool add) {
            for (int i = 0; i < sheets; ++i)
                g.change(u*sheets+i, v*sheets+(i+s)%sheets, add);
        };
        int old = g.score(), removed = -1;
        bool add = !g.has(a*sheets, b*sheets+shift);
        if (simple && add) {
            for (int j = 0; j < sheets; ++j)
                if (g.has(a*sheets, b*sheets+j)) {
                    removed = j;
                    toggle(a, b, j, false);
                    break;
                }
        }
        toggle(a, b, shift, add);
        if (!g.twice_cycles && g.deficit < best) {
            best = g.deficit;
            checkpoint(g, path);
            std::cout << "Orbit step " << step << ": deficit " << best << ", cycles 0" << std::endl;
            if (best == 0) return 0;
        }
        double cooling = 1.0 - static_cast<double>(step)/steps;
        double temp = 0.12 + 1.7*cooling*cooling;
        if (g.score() > old && unit(rng) >= std::exp(double(old-g.score())/(sheets*temp))) {
            toggle(a, b, shift, !add);
            if (removed >= 0) toggle(a, b, removed, true);
        }
    }
    std::cout << "Orbit search done: best C4-free deficit " << best << std::endl;
    return 0;
}

int main(int argc, char **argv) {
    if (argc == 7 && std::string(argv[1]) == "--cyclic-lift") {
        const std::string base = argv[3];
        if (base != "simple" && base != "multi") return 2;
        return orbit_search(argv[4], argv[5], argv[6], std::stoi(argv[2]), base == "simple");
    }
    const bool exchanges = argc == 6 && std::string(argv[5]) == "--c4-free";
    if (argc != 5 && !exchanges) {
        std::cerr << "Usage: rewire185 seed.edges random-seed restarts steps-per-restart [--c4-free]\n"
                  << "       rewire185 --cyclic-lift sheets simple|multi random-seed steps best.edges\n";
        return 2;
    }
    std::ifstream input(argv[1]);
    Graph initial;
    for (int u, v; input >> u >> v;) {
        if (u < 0 || v >= n || u >= v || initial.has(u, v)) return 2;
        initial.change(u, v, true);
    }
    if (!input.eof() || initial.deficit == target*n) return 2;
    if (exchanges && initial.twice_cycles != 0) return 2;
    std::mt19937 rng(std::stoul(argv[2]));
    int restarts = std::stoi(argv[3]), steps = std::stoi(argv[4]);
    std::uniform_real_distribution<double> unit(0, 1);
    Graph champion = initial;
    const std::string output = std::string(argv[1]) + "." + argv[2] + ".best";
    std::cout << "Initial deficit " << champion.deficit << ", cycles "
              << champion.twice_cycles / 2 << std::endl;
    if (champion.score() == 0) return 0;
    if (exchanges) checkpoint(champion, output);
    for (int r = 0; r < restarts; ++r) {
        Graph g = r % 3 == 0 ? initial : champion;
        for (int step = 0; step < steps; ++step) {
            int a = rng() % n, b = rng() % n;
            if (rng() % 3) {
                for (int j = 0; j < 8; ++j) {
                    int c = rng() % n;
                    if (g.adj[c].size() < g.adj[a].size()) a = c;
                }
            }
            if (a == b) continue;
            bool add = !g.has(a, b);
            int old = g.score(), c = -1, d = -1;
            std::vector<Edge> removed;
            if (exchanges && add) {
                if (!grow(g, a, b, rng, removed)) {
                    for (auto [u, v] : removed) g.change(u, v, true);
                    continue;
                }
                if (g.twice_cycles) throw std::logic_error("Exchange introduced a four-cycle");
            } else if (add && rng() % 5 != 0) {
                c = rng() % 2 ? b : rng() % n;
                if (!g.adj[c].empty()) {
                    d = g.adj[c][rng() % g.adj[c].size()];
                    g.change(c, d, false);
                } else {
                    c = -1;
                }
            }
            if (!exchanges || !add) g.change(a, b, add);
            if (g.score() < champion.score()) {
                champion = g;
                std::cout << "Improved " << r << ' ' << step << ": deficit "
                          << g.deficit << ", cycles " << g.twice_cycles / 2 << std::endl;
                checkpoint(g, output);
                if (g.score() == 0) return 0;
            }
            double f = 1.0 - static_cast<double>(step) / steps;
            double temp = 0.1 + (0.7 + 0.7*(r % 3))*f*f;
            if (g.score() > old && unit(rng) >= std::exp((old - g.score())/temp)) {
                g.change(a, b, !add);
                if (c >= 0) g.change(c, d, true);
                for (auto [u, v] : removed) g.change(u, v, true);
            }
        }
        std::cout << "Finished restart " << r << std::endl;
    }
    std::cout << "No witness at this budget." << std::endl;
}
