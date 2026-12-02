#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <map>
#include <string>

int main() {
    std::map<int, std::uint64_t> histogram, best_shapes;
    std::uint64_t candidates = 0, saturated = 0;
    int order = 0, best = -1;
    std::string line, witness;
    while (std::getline(std::cin, line)) {
        if (line == ">>graph6<<" || line.empty()) continue;
        const int n = line[0] - 63;
        if (n < 1 || n > 62 || (order && n != order) ||
            line.size() != 1 + static_cast<std::size_t>((n * (n - 1) / 2 + 5) / 6)) {
            std::cerr << "Expected graph6 of one order in [1, 62]\n";
            return 1;
        }
        order = n;
        ++candidates;
        std::array<std::uint64_t, 62> adj{};
        int edge_index = 0;
        for (int v = 1; v < n; ++v) {
            for (int u = 0; u < v; ++u, ++edge_index) {
                if (((line[1 + edge_index / 6] - 63) >> (5 - edge_index % 6)) & 1) {
                    adj[u] |= std::uint64_t{1} << v;
                    adj[v] |= std::uint64_t{1} << u;
                }
            }
        }
        bool maximal = true;
        int delta = n, edges = 0;
        for (int u = 0; u < n; ++u) {
            const auto degree = std::popcount(adj[u]);
            if (degree < delta) delta = degree;
            edges += degree;
            std::uint64_t two_steps = 0;
            for (auto a = adj[u]; a; a &= a - 1)
                two_steps |= adj[std::countr_zero(a)];
            for (int v = u + 1; v < n; ++v) {
                const auto common = adj[u] & adj[v];
                if (common & (common - 1)) {
                    std::cerr << "Input is not C4-free: " << line << '\n';
                    return 1;
                }
                if (!(adj[u] & (std::uint64_t{1} << v)) && !(two_steps & adj[v]))
                    maximal = false;
            }
        }
        if (!maximal) continue;
        ++saturated;
        ++histogram[delta];
        if (delta > best) {
            best = delta;
            witness = line;
            best_shapes.clear();
        }
        if (delta == best) ++best_shapes[edges / 2];
    }
    if (!candidates || !saturated) {
        std::cerr << "Expected at least one saturated graph\n";
        return 1;
    }
    int root = 0;
    while ((root + 1) * (root + 1) <= order) ++root;
    std::cout << order << '\t' << candidates << '\t' << saturated << '\t'
              << best << '\t' << root - best << '\t' << witness << '\t';
    const auto print_histogram = [](const auto& counts) {
        bool first = true;
        for (const auto& [value, count] : counts) {
            if (!first) std::cout << ',';
            std::cout << value << ':' << count;
            first = false;
        }
    };
    print_histogram(histogram);
    std::cout << '\t';
    print_histogram(best_shapes);
    std::cout << '\n';
}
