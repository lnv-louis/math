#include <algorithm>
#include <cassert>
#include <fstream>
#include <iostream>
#include <numeric>
#include <random>
#include <string>
#include <utility>
#include <vector>

using Edge = std::pair<int, int>;
using RNG = std::mt19937;

struct Process {
    int n;
    std::vector<std::vector<int>> neighbors;
    std::vector<std::vector<int>> position;
    std::vector<std::vector<bool>> covered;
    std::vector<int> open_degree;
    std::vector<Edge> open;

    explicit Process(int n)
        : n(n), neighbors(n), position(n, std::vector<int>(n, -1)),
          covered(n, std::vector<bool>(n)), open_degree(n, n-1) {
        open.reserve(n*(n-1)/2);
        for (int a = 0; a < n; ++a)
            for (int b = a+1; b < n; ++b) {
                position[a][b] = position[b][a] = int(open.size());
                open.emplace_back(a, b);
            }
    }

    void close(int a, int b) {
        int i = position[a][b];
        if (i < 0) return;
        auto [x, y] = open.back();
        open[i] = {x, y};
        position[x][y] = position[y][x] = i;
        open.pop_back();
        position[a][b] = position[b][a] = -1;
        --open_degree[a];
        --open_degree[b];
    }

    void add(int a, int b) {
        assert(position[a][b] >= 0);
        close(a, b);
        for (int x : neighbors[a]) {
            covered[b][x] = covered[x][b] = true;
            for (int y : neighbors[x]) close(b, y);
            for (int y : neighbors[b]) close(x, y);
        }
        for (int x : neighbors[b]) {
            covered[a][x] = covered[x][a] = true;
            for (int y : neighbors[x]) close(a, y);
        }
        neighbors[a].push_back(b);
        neighbors[b].push_back(a);
    }

    bool compatible(int a, int b) const {
        return position[a][b] >= 0 && !covered[a][b];
    }

    void seed_triangles(const std::vector<int>& order, int start) {
        while (start+2 < n) {
            int a = order[start++], b = order[start++], c = order[start++];
            add(a, b);
            add(b, c);
            add(a, c);
        }
        while (start < n) {
            int a = order[start++];
            bool added = false;
            for (int b : order) {
                if (!compatible(a, b)) continue;
                for (int c : order)
                    if (compatible(a, c) && compatible(b, c)) {
                        add(a, b);
                        add(b, c);
                        add(a, c);
                        added = true;
                        break;
                    }
                if (added) break;
            }
            assert(added);
        }
    }

    int pick_low_degree(int partner, RNG& rng) const {
        int chosen = -1, best = n, ties = 0;
        for (int a = 0; a < n; ++a) {
            if ((partner < 0 ? open_degree[a] <= 0 : position[partner][a] < 0)
                || int(neighbors[a].size()) > best) continue;
            if (int(neighbors[a].size()) < best) {
                best = int(neighbors[a].size());
                ties = 0;
            }
            if (std::uniform_int_distribution<int>(1, ++ties)(rng) == 1) chosen = a;
        }
        assert(chosen >= 0);
        return chosen;
    }

    void finish(bool balance, RNG& rng) {
        while (!open.empty()) {
            if (balance) {
                int a = pick_low_degree(-1, rng);
                add(a, pick_low_degree(a, rng));
            } else {
                auto [a, b] = open[std::uniform_int_distribution<int>(0, int(open.size())-1)(rng)];
                add(a, b);
            }
        }
    }

    void write(const std::string& path) const {
        std::ofstream f(path);
        f << n << '\n';
        for (int a = 0; a < n; ++a) {
            auto row = neighbors[a];
            std::sort(row.begin(), row.end());
            for (int b : row) if (a < b) f << a << ' ' << b << '\n';
        }
        assert(f);
    }
};

int main(int argc, char** argv) {
    if (argc < 5 || argc > 6) return 2;
    int n = std::stoi(argv[1]);
    std::string mode = argv[2];
    if (n < 6 || (mode != "uniform" && mode != "balance" && mode != "triangles" && mode != "witness")
        || (mode == "witness" && (n < 54 || argc != 6))) return 2;
    RNG rng(std::stoul(argv[3]));
    Process p(n);
    if (mode == "triangles" || mode == "witness") {
        std::vector<int> order(n);
        std::iota(order.begin(), order.end(), 0);
        std::shuffle(order.begin(), order.end(), rng);
        int start = 0;
        if (mode == "witness") {
            std::ifstream f(argv[5]);
            std::vector<Edge> seed;
            int size = 0, a, b;
            f >> size;
            if (size != 27) return 2;
            while (f >> a >> b) {
                if (a < 0 || b >= size || b <= a) return 2;
                seed.emplace_back(a, b);
            }
            for (; start+size <= n; start += size)
                for (auto [u, v] : seed) p.add(order[start+u], order[start+v]);
        }
        p.seed_triangles(order, start);
    }
    p.finish(mode != "uniform", rng);
    p.write(argv[4]);
}
