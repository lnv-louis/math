#include <bit>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <random>
#include <stdexcept>
#include <string>
#include <vector>

using Mask = std::uint32_t;

struct Graph {
    std::vector<Mask> adj;

    Mask vertices() const { return (Mask{1} << adj.size()) - 1; }

    void edge(int a, int b) {
        adj[a] |= Mask{1} << b;
        adj[b] |= Mask{1} << a;
    }

    bool clique(Mask remaining, int need) const {
        if (!need) return true;
        while (std::popcount(remaining) >= need) {
            const int v = std::countr_zero(remaining);
            remaining &= remaining - 1;
            if (clique(remaining & adj[v], need - 1)) return true;
        }
        return false;
    }

    bool colorable(Mask remaining, int limit, Mask *classes, int used) const {
        if (!remaining) return true;
        int best = -1, max_sat = -1, max_degree = -1;
        unsigned forbidden = 0;
        for (Mask m = remaining; m; m &= m - 1) {
            const int v = std::countr_zero(m);
            unsigned blocked = 0;
            for (int c = 0; c < used; ++c)
                if (classes[c] & adj[v]) blocked |= 1u << c;
            const int sat = std::popcount(blocked);
            if (sat == limit) return false;
            const int degree = std::popcount(remaining & adj[v]);
            if (sat > max_sat || (sat == max_sat && degree > max_degree)) {
                best = v;
                max_sat = sat;
                max_degree = degree;
                forbidden = blocked;
            }
        }
        const Mask bit = Mask{1} << best;
        for (int c = 0; c < used; ++c) {
            if (forbidden & (1u << c)) continue;
            classes[c] |= bit;
            if (colorable(remaining ^ bit, limit, classes, used)) return true;
            classes[c] ^= bit;
        }
        if (used == limit) return false;
        classes[used] = bit;
        return colorable(remaining ^ bit, limit, classes, used + 1);
    }

    bool colorable(Mask remaining, int limit) const {
        Mask classes[7]{};
        return colorable(remaining, limit, classes, 0);
    }

    bool split(Mask side) const {
        const Mask other = vertices() ^ side;
        return std::popcount(side) >= 4 && std::popcount(other) >= 4 &&
               !colorable(side, 3) && !colorable(other, 3);
    }
};

void self_test() {
    Graph c5{std::vector<Mask>(5)};
    for (int i = 0; i < 5; ++i) c5.edge(i, (i + 1) % 5);
    if (!c5.clique(c5.vertices(), 2) || c5.clique(c5.vertices(), 3) ||
        c5.colorable(c5.vertices(), 2) || !c5.colorable(c5.vertices(), 3) || c5.split(3))
        throw std::logic_error("C5 mismatch");
    Graph join{std::vector<Mask>(9)};
    for (int i = 0; i < 5; ++i) join.edge(i, (i + 1) % 5);
    for (int i = 5; i < 9; ++i)
        for (int j = 0; j < i; ++j) join.edge(i, j);
    if (!join.clique(join.vertices(), 6) || join.clique(join.vertices(), 7) ||
        join.colorable(join.vertices(), 6) || !join.colorable(join.vertices(), 7) ||
        !join.split(0b001100011))
        throw std::logic_error("C5 join K4 mismatch");
    std::cout << "self-test: C5 and C5 join K4 match known clique, coloring and split results\n";
}

int main(int argc, char **argv) {
    if (argc == 2 && std::string(argv[1]) == "--self-test") {
        self_test();
        return 0;
    }
    if (argc != 5) {
        std::cerr << "usage: tihany vertices edge-percent trials seed\n";
        return 2;
    }
    const int n = std::stoi(argv[1]), percent = std::stoi(argv[2]), trials = std::stoi(argv[3]);
    const auto seed = std::stoull(argv[4]);
    if (n < 7 || n > 30 || percent < 0 || percent > 100 || trials < 1) return 2;
    std::mt19937_64 graphs(seed);
    std::mt19937_64 partitions(seed);
    int eligible = 0, exhaustive = 0;
    const auto start = std::chrono::steady_clock::now();
    for (int trial = 1; trial <= trials; ++trial) {
        Graph graph{std::vector<Mask>(n)};
        for (int i = 0; i < n; ++i)
            for (int j = 0; j < i; ++j)
                if (graphs() % 100 < static_cast<unsigned>(percent)) graph.edge(i, j);
        const Mask all = graph.vertices();
        if (graph.clique(all, 7) || graph.colorable(all, 6) || !graph.colorable(all, 7))
            continue;
        ++eligible;
        bool found = false;
        for (int i = 0; i < 128 && !found; ++i) found = graph.split(partitions() & all);
        if (found) continue;
        ++exhaustive;
        for (Mask side = 1; side < all && !found; side += 2) found = graph.split(side);
        if (!found) {
            std::cout << "counterexample trial=" << trial << " adjacency masks:";
            for (Mask adj : graph.adj) std::cout << ' ' << adj;
            std::cout << '\n';
            return 1;
        }
    }
    const auto seconds = std::chrono::duration<double>(std::chrono::steady_clock::now() - start);
    std::cout << "n=" << n << " edge-percent=" << percent << " trials=" << trials << " seed=" << seed
              << " eligible=" << eligible << " exhaustive=" << exhaustive
              << " no counterexample seconds=" << seconds.count() << '\n';
}
