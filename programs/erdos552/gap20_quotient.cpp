#include <algorithm>
#include <cmath>
#include <fstream>
#include <iostream>
#include <random>
#include <set>
#include <string>
#include <utility>
#include <vector>

int main(int argc, char **argv) {
    if (argc != 6) return 2;
    const int n = std::stoi(argv[1]), cap = std::stoi(argv[2]);
    const int steps = std::stoi(argv[4]);
    if (n < 21 || cap < 1 || steps < 1) return 2;
    std::mt19937 rng(std::stoul(argv[3]));
    std::vector<std::set<int>> adj(n);
    std::vector counts(n, std::vector<int>(n));
    std::vector<std::pair<int,int>> edges;
    std::uniform_real_distribution<double> unit(0, 1);
    long score = 0;
    auto loss = [cap](int count) {
        const int excess = std::max(0, count-cap);
        return excess*excess;
    };
    auto toggle = [&](int a, int b, int sign) {
        if (sign < 0) {
            adj[a].erase(b);
            adj[b].erase(a);
        }
        auto update = [&](int x, int y) {
            int &value = counts[std::min(x,y)][std::max(x,y)];
            score -= loss(value);
            value += sign;
            score += loss(value);
        };
        for (int v : adj[a]) update(b,v);
        for (int v : adj[b]) update(a,v);
        if (sign > 0) {
            adj[a].insert(b);
            adj[b].insert(a);
        }
    };
    for (int a = 0; a < n; ++a) for (int b = a+1; b < n; ++b) {
        const int diff = b-a;
        if (std::min(diff,n-diff) > 10 || (a%2 == 0 && b == a+1)) continue;
        edges.emplace_back(a,b);
        toggle(a,b,1);
    }
    long best = score;
    auto champion = edges;
    for (int i = 0; i < steps && best; ++i) {
        const int p = rng()%edges.size(), q = rng()%edges.size();
        auto [a,b] = edges[p];
        auto [c,d] = edges[q];
        if (rng()%2) std::swap(c,d);
        if (a == c || a == d || b == c || b == d || adj[a].contains(c) || adj[b].contains(d)) continue;
        const long previous = score;
        toggle(a,b,-1); toggle(c,d,-1);
        toggle(a,c,1); toggle(b,d,1);
        const double temperature = 1.4*std::pow(0.05,i/(double)steps);
        if (score <= previous || unit(rng) < std::exp((previous-score)/temperature)) {
            edges[p] = std::minmax(a,c);
            edges[q] = std::minmax(b,d);
            if (score < best) {
                best = score;
                champion = edges;
            }
        } else {
            toggle(a,c,-1); toggle(b,d,-1);
            toggle(a,b,1); toggle(c,d,1);
        }
    }
    std::sort(champion.begin(),champion.end());
    std::ofstream out(argv[5]);
    for (auto [a,b] : champion) out << a << ' ' << b << '\n';
    std::cout << "Best score " << best << '\n';
}
