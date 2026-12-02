#include <algorithm>
#include <array>
#include <cmath>
#include <fstream>
#include <iostream>
#include <random>
#include <string>
#include <utility>
#include <vector>

using Edge = std::pair<int, int>;
using RNG = std::mt19937;

struct Graph {
    int n, edges = 0;
    std::vector<std::vector<unsigned char>> adjacency;
    std::vector<std::vector<int>> neighbors;
    explicit Graph(int size) : n(size), adjacency(n, std::vector<unsigned char>(n)),
                               neighbors(n) {}
    int degree(int u) const { return int(neighbors[u].size()); }
    void edit(int u, int v, bool add) {
        adjacency[u][v] = adjacency[v][u] = add;
        for (auto [x, y] : {Edge(u, v), Edge(v, u)}) {
            auto &row = neighbors[x];
            if (add) row.push_back(y);
            else {
                auto it = std::find(row.begin(), row.end(), y);
                *it = row.back();
                row.pop_back();
            }
        }
        edges += add ? 1 : -1;
    }
    std::pair<int, int> score() const {
        int minimum = n;
        for (int u = 0; u < n; ++u) minimum = std::min(minimum, degree(u));
        return {minimum, edges};
    }
};

int add_field(int q, int a, int b) {
    if (q == 16) return a ^ b;
    if (q == 25) return (a+b)%5 + 5*((a/5+b/5)%5);
    return (a+b)%q;
}

int multiply(int q, int a, int b) {
    if (q == 16) {
        int c = 0;
        for (; b; b >>= 1) {
            if (b & 1) c ^= a;
            a <<= 1;
            if (a & 16) a ^= 19;
        }
        return c;
    }
    if (q == 25) {
        int x = a%5, y = a/5, z = b%5, w = b/5;
        return (x*z+3*y*w)%5 + 5*((x*w+y*z)%5);
    }
    return a*b%q;
}

Graph polarity(int q) {
    std::vector<std::array<int, 3>> points;
    for (int i = 0; i < q; ++i)
        for (int j = 0; j < q; ++j) points.push_back({1, i, j});
    for (int i = 0; i < q; ++i) points.push_back({0, 1, i});
    points.push_back({0, 0, 1});
    Graph g(int(points.size()));
    for (int u = 0; u < g.n; ++u)
        for (int v = u+1; v < g.n; ++v) {
            auto [x,y,z] = points[u];
            auto [a,b,c] = points[v];
            int bxy = add_field(q, add_field(q, multiply(q,x,c), multiply(q,y,b)),
                                multiply(q,z,a));
            if (bxy == 0) g.edit(u,v,true);
        }
    return g;
}

Graph induced(const Graph &parent, const std::vector<int> &live) {
    int n = int(live.size());
    std::vector<int> index(parent.n,-1);
    Graph g(n);
    for (int u = 0; u < n; ++u) index[live[u]] = u;
    for (int u = 0; u < n; ++u)
        for (int v : parent.neighbors[live[u]]) if (index[v] > u) g.edit(u,index[v],true);
    return g;
}

Graph seed(const Graph &parent, int n, RNG &rng, bool greedy) {
    std::vector<int> live(parent.n), degree(parent.n);
    for (int u = 0; u < parent.n; ++u) {
        live[u] = u;
        degree[u] = parent.degree(u);
    }
    while (int(live.size()) > n) {
        int pos = rng()%live.size();
        int best = -1000000;
        for (int trial = 0; greedy && trial < 48; ++trial) {
            int j = rng()%live.size(), u = live[j];
            int score = -24*degree[u];
            for (int v : parent.neighbors[u])
                if (degree[v] >= 0) score -= std::max(0, degree[u]+2-degree[v]);
            if (score > best) { pos = j; best = score; }
        }
        int u = live[pos];
        degree[u] = -1;
        for (int v : parent.neighbors[u]) if (degree[v] >= 0) --degree[v];
        live[pos] = live.back();
        live.pop_back();
    }
    return induced(parent, live);
}

Graph pencil_seed(const Graph &parent, int n, int q, RNG &rng) {
    std::vector<int> live, off_tangent;
    int deleted = parent.n-n;
    std::vector<int> slopes(q);
    for (int i = 0; i < q; ++i) slopes[i] = i;
    std::shuffle(slopes.begin(), slopes.end(), rng);
    int lines = (deleted-1+q-1)/q;
    slopes.resize(lines-1);
    for (int u = 0; u < parent.n; ++u) {
        int y = u < q*q ? u/q : u < q*q+q ? 1 : 0;
        int z = u < q*q ? u%q : u < q*q+q ? u-q*q : 1;
        if (z == 0) continue;
        bool remove = std::any_of(slopes.begin(), slopes.end(), [&](int slope) {
            return y == multiply(q,slope,z);
        });
        (remove ? off_tangent : live).push_back(u);
    }
    std::shuffle(off_tangent.begin(), off_tangent.end(), rng);
    live.insert(live.end(), off_tangent.begin(),
                off_tangent.begin()+(n-int(live.size())));
    return induced(parent,live);
}

int cost(int d, int target) {
    int missing = std::max(0,target-d);
    return 5*missing*missing-d;
}

std::pair<int, int> improve(Graph &g, Graph &best, RNG &rng, int steps) {
    int target = int(std::sqrt(g.n));
    std::uniform_real_distribution<double> unit(0,1);
    int accepted = 0, kicked = 0;
    int edge_floor = g.edges - g.n/12;
    for (int iter = 0; iter < steps; ++iter) {
        int u = rng()%g.n, v = rng()%g.n;
        double cooling = 1.0 - double(iter)/steps;
        if (iter % 97 == 0 && g.edges > edge_floor && g.degree(u) > 0) {
            v = g.neighbors[u][rng()%g.degree(u)];
            int loss = cost(g.degree(u)-1,target)-cost(g.degree(u),target)
                     + cost(g.degree(v)-1,target)-cost(g.degree(v),target);
            if (unit(rng) < std::exp(-loss/(12*cooling+0.08))) {
                g.edit(u,v,false);
                ++kicked;
            }
            continue;
        }
        for (int j = 0; j < 15; ++j) {
            int x = rng()%g.n;
            if (g.degree(x) < g.degree(u)) u=x;
        }
        if (u == v || g.adjacency[u][v]) continue;
        std::vector<Edge> paths;
        for (int x : g.neighbors[u]) {
            for (int y : g.neighbors[v])
                if (g.adjacency[x][y]) paths.emplace_back(x,y);
            if (paths.size() > 8) break;
        }
        if (paths.size() > 8) continue;
        std::vector<Edge> removed;
        int gain = cost(g.degree(u),target)-cost(g.degree(u)+1,target)
                 + cost(g.degree(v),target)-cost(g.degree(v)+1,target);
        g.edit(u,v,true);
        while (!paths.empty()) {
            Edge chosen;
            int best_repair = -1000000;
            for (auto [x,y] : paths) {
                for (auto [a,b] : {Edge(u,x),Edge(x,y),Edge(y,v)}) {
                    int covers = 0;
                    for (auto [s,t] : paths)
                        covers += (a==u && b==s) || (a==s && b==t)
                               || (a==t && b==s) || (a==t && b==v);
                    int loss = cost(g.degree(a)-1,target)-cost(g.degree(a),target)
                             + cost(g.degree(b)-1,target)-cost(g.degree(b),target);
                    int value = 10*covers-loss+int(rng()%4);
                    if (value > best_repair) { best_repair = value; chosen={a,b}; }
                }
            }
            auto [a,b] = chosen;
            gain -= cost(g.degree(a)-1,target)-cost(g.degree(a),target)
                  + cost(g.degree(b)-1,target)-cost(g.degree(b),target);
            g.edit(a,b,false);
            removed.push_back(chosen);
            std::erase_if(paths, [&](Edge path) {
                auto [x,y] = path;
                return (a==u && b==x) || (a==x && b==y) || (a==y && b==x)
                    || (a==y && b==v);
            });
        }
        double temp = 6*cooling + 0.08;
        if (g.edges < edge_floor || (gain < 0 && unit(rng) >= std::exp(gain/temp))) {
            g.edit(u,v,false);
            for (auto [a,b] : removed) g.edit(a,b,true);
        } else {
            ++accepted;
            if (g.score() > best.score()) best = g;
        }
    }
    return {accepted, kicked};
}

void write(const std::string &name, const Graph &g) {
    std::ofstream out(name);
    out << g.n << '\n';
    for (int u = 0; u < g.n; ++u)
        for (int v : g.neighbors[u]) if (u < v) out << u << ' ' << v << '\n';
}

int search_edge_seed(char **argv) {
    std::ifstream input(argv[2]);
    int order=0, u, v;
    int n = std::stoi(argv[3]), trials = std::stoi(argv[4]), steps = std::stoi(argv[5]);
    if (!(input >> order) || n < 2 || n > order || trials < 1 || steps < 1) return 2;
    Graph parent(order);
    while (input >> u) {
        if (!(input >> v) || u < 0 || u >= v || v >= order || parent.adjacency[u][v])
            return 2;
        parent.edit(u,v,true);
    }
    if (!input.eof()) return 2;
    RNG rng(5520500+n+order);
    std::vector<Graph> seeds;
    for (int i = 0; i < trials; ++i) seeds.push_back(seed(parent,n,rng,i%8!=0));
    std::sort(seeds.begin(), seeds.end(), [](const Graph &a, const Graph &b) {
        return a.score() > b.score();
    });
    auto base = seeds.front(), best = base;
    for (int i = 0; i < std::min(8,trials); ++i) improve(seeds[i],best,rng,steps);
    std::string prefix = argv[6];
    write(prefix+"-baseline.edges",base);
    write(prefix+"-edited.edges",best);
    return 0;
}

int main(int argc, char **argv) {
    if (argc == 7 && std::string(argv[1]) == "--edge-seed") return search_edge_seed(argv);
    if (argc != 5) return 2;
    int n = std::stoi(argv[1]), q = std::stoi(argv[2]);
    int trials = std::stoi(argv[3]), steps = std::stoi(argv[4]);
    if ((q != 16 && q != 25 && q != 37) || n < 2 || n > q*q+q+1
        || trials < 1 || steps < 1) return 2;
    RNG rng(5520200+n+q);
    const auto parent = polarity(q);
    std::vector<Graph> seeds;
    for (int i = 0; i < trials; ++i) seeds.push_back(seed(parent,n,rng,i%8!=0));
    if (parent.n-n >= q+1)
        for (int i = 0; i < trials/2; ++i) seeds.push_back(pencil_seed(parent,n,q,rng));
    std::sort(seeds.begin(), seeds.end(), [](const Graph &a, const Graph &b) {
        return a.score() > b.score();
    });
    auto base = seeds.front(), best = base;
    int accepted = 0, kicked = 0;
    for (int i = 0; i < std::min(8,trials); ++i) {
        auto [a, k] = improve(seeds[i],best,rng,steps);
        accepted += a;
        kicked += k;
    }
    auto id = std::to_string(n)+"-q"+std::to_string(q);
    write("gap-"+id+"-baseline.edges",base);
    write("gap-"+id+"-edited.edges",best);
    std::cout << "N=" << n << " q=" << q << " baseline delta=" << base.score().first
              << " m=" << base.edges << " edited delta=" << best.score().first
              << " m=" << best.edges << " repaired=" << accepted
              << " kick_deletions=" << kicked << '\n';
}
