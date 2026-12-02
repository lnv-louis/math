#include <algorithm>
#include <array>
#include <cmath>
#include <fstream>
#include <iostream>
#include <random>
#include <string>
#include <vector>

constexpr int n = 185;

struct Graph {
    std::array<std::vector<int>, n> adj{};
    std::array<std::array<int, n>, n> common{};
    int deficit = 12*n;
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
                deficit += adj[a].size() < 12;
            }
            for (int w : adj[a]) {
                int x = std::min(w, b), y = std::max(w, b);
                int &c = common[x][y];
                twice_cycles += add ? c++ : - --c;
            }
        }
        if (add) {
            deficit -= (adj[u].size() < 12) + (adj[v].size() < 12);
            adj[u].push_back(v);
            adj[v].push_back(u);
        }
    }

    int score() const { return 3*deficit + 2*twice_cycles; }
};

int main(int argc, char **argv) {
    if (argc != 5) {
        std::cerr << "Usage: rewire185 seed.edges random-seed restarts steps-per-restart\n";
        return 2;
    }
    std::ifstream input(argv[1]);
    Graph initial;
    for (int u, v; input >> u >> v;) {
        if (u < 0 || v >= n || u >= v || initial.has(u, v)) return 2;
        initial.change(u, v, true);
    }
    if (!input.eof() || initial.deficit == 12*n) return 2;
    std::mt19937 rng(std::stoul(argv[2]));
    int restarts = std::stoi(argv[3]), steps = std::stoi(argv[4]);
    std::uniform_real_distribution<double> unit(0, 1);
    Graph champion = initial;
    std::cout << "Initial deficit " << champion.deficit << ", cycles "
              << champion.twice_cycles / 2 << std::endl;
    if (champion.score() == 0) return 0;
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
            if (add && rng() % 5 != 0) {
                c = rng() % 2 ? b : rng() % n;
                if (!g.adj[c].empty()) {
                    d = g.adj[c][rng() % g.adj[c].size()];
                    g.change(c, d, false);
                } else {
                    c = -1;
                }
            }
            g.change(a, b, add);
            if (g.score() < champion.score()) {
                champion = g;
                std::cout << "Improved " << r << ' ' << step << ": deficit "
                          << g.deficit << ", cycles " << g.twice_cycles / 2 << std::endl;
                std::ofstream out(std::string(argv[1]) + "." + argv[2] + ".best");
                for (int i = 0; i < n; ++i)
                    for (int j : g.adj[i])
                        if (i < j) out << i << ' ' << j << '\n';
                if (g.score() == 0) return 0;
            }
            double f = 1.0 - static_cast<double>(step) / steps;
            double temp = 0.1 + (0.7 + 0.7*(r % 3))*f*f;
            if (g.score() > old && unit(rng) >= std::exp((old - g.score())/temp)) {
                g.change(a, b, !add);
                if (c >= 0) g.change(c, d, true);
            }
        }
        std::cout << "Finished restart " << r << std::endl;
    }
    std::cout << "No witness at this budget." << std::endl;
}
