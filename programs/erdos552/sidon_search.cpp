#include <algorithm>
#include <cmath>
#include <iostream>
#include <numeric>
#include <random>
#include <vector>

struct Group {
    std::vector<int> factors, stride, negative, doubling;
    int n = 1;

    explicit Group(std::vector<int> f) : factors(f) {
        for (int m : factors) { stride.push_back(n); n *= m; }
        negative.resize(n);
        doubling.resize(n);
        for (int x = 0; x < n; ++x) {
            int neg = 0, twice = 0;
            for (size_t i = 0; i < factors.size(); ++i) {
                int m = factors[i], s = stride[i], a = (x / s) % m;
                neg += ((m - a) % m) * s;
                twice += ((2 * a) % m) * s;
            }
            negative[x] = neg;
            doubling[twice] = 1;
        }
    }

    int difference(int x, int y) const {
        if (factors.size() == 1) return x >= y ? x-y : x-y+n;
        int result = 0;
        for (size_t i = 0; i < factors.size(); ++i) {
            int m = factors[i], a = x % m - y % m;
            result += (a < 0 ? a + m : a) * stride[i];
            x /= m;
            y /= m;
        }
        return result;
    }

    int distance(int x, int y) const {
        int d = difference(x, y);
        return std::min(d, negative[d]);
    }
};

struct Template {
    int n;
    std::vector<int> marks;
};

std::vector<int> transfer(const Group& g, int k, bool no_loops,
                          const std::vector<Template>& templates, std::mt19937& rng) {
    if (g.factors.size() != 1) return {};
    std::vector<int> order(templates.size());
    std::iota(order.begin(), order.end(), 0);
    std::stable_sort(order.begin(), order.end(), [&](int a, int b) {
        return std::abs(templates[a].n-g.n) < std::abs(templates[b].n-g.n);
    });
    int tried = 0;
    for (int i : order) {
        const auto& t = templates[i];
        if (static_cast<int>(t.marks.size()) < k || ++tried > 5) continue;
        for (int run = 0; run < 240; ++run) {
            int u = 1;
            if (run >= static_cast<int>(t.marks.size()))
                do { u = 1 + rng() % (t.n-1); } while (std::gcd(u,t.n) != 1);
            int anchor = t.marks[run % t.marks.size()];
            std::vector<int> marks, selected;
            for (int a : t.marks) {
                int x = (u * ((a-anchor+t.n)%t.n) % t.n) % g.n;
                if (!no_loops || !g.doubling[x]) marks.push_back(x);
            }
            std::shuffle(marks.begin(), marks.end(), rng);
            std::vector<bool> used(g.n);
            for (int x : marks) {
                std::vector<int> ds;
                bool ok = true;
                for (int y : selected) {
                    int d = g.distance(x,y);
                    if (d == g.negative[d] || used[d] ||
                        std::find(ds.begin(),ds.end(),d) != ds.end()) {
                        ok = false;
                        break;
                    }
                    ds.push_back(d);
                }
                if (!ok) continue;
                for (int d : ds) used[d] = true;
                selected.push_back(x);
                if (static_cast<int>(selected.size()) == k) return selected;
            }
        }
    }
    return {};
}

std::vector<int> anneal(const Group& g, int k, bool no_loops, int steps, std::mt19937& rng) {
    std::vector<int> points;
    int distances = 0;
    for (int x = 0; x < g.n; ++x) {
        if (!no_loops || !g.doubling[x]) points.push_back(x);
        distances += x < g.negative[x];
    }
    if (static_cast<int>(points.size()) < k || distances < k*(k-1)/2) return {};
    std::uniform_real_distribution<double> random(0,1);
    for (int run = 0; run < 6; ++run) {
        std::shuffle(points.begin(),points.end(),rng);
        std::vector<int> a(points.begin(),points.begin()+k), ct(g.n);
        std::vector<bool> used(g.n);
        int score = 0;
        auto insert = [&](int d) { score += ct[d]++ + (d == g.negative[d]); };
        auto erase = [&](int d) { score -= --ct[d] + (d == g.negative[d]); };
        for (int i = 0; i < k; ++i) {
            used[a[i]] = true;
            for (int j = 0; j < i; ++j) insert(g.distance(a[i],a[j]));
        }
        for (int t = 0; t <= steps; ++t) {
            if (!score) return a;
            if (t == steps) break;
            int x = points[rng()%points.size()], i = rng()%k, y = a[i];
            if (used[x]) continue;
            int old = score;
            for (int j = 0; j < k; ++j) if (i != j) {
                erase(g.distance(y,a[j]));
                insert(g.distance(x,a[j]));
            }
            double temperature = .22 + 1.1 * (1. - double(t)/steps);
            if (score <= old || random(rng) < std::exp((old-score)/temperature)) {
                a[i] = x;
                used[x] = true;
                used[y] = false;
            } else {
                for (int j = 0; j < k; ++j) if (i != j) {
                    erase(g.distance(x,a[j]));
                    insert(g.distance(y,a[j]));
                }
            }
        }
    }
    return {};
}

int main() {
    int count;
    std::cin >> count;
    std::vector<Template> templates(count);
    for (auto& t : templates) {
        int k;
        std::cin >> t.n >> k;
        t.marks.resize(k);
        for (int& a : t.marks) std::cin >> a;
    }
    int k, steps, rank;
    while (std::cin >> k >> steps >> rank) {
        std::vector<int> factors(rank);
        for (int& m : factors) std::cin >> m;
        Group g(factors);
        std::seed_seq seed(factors.begin(),factors.end());
        std::mt19937 rng(seed);
        std::vector<int> a;
        bool no_loops = false;
        for (bool loop_free : {false, true}) {
            if (loop_free && g.n % 2) continue;
            int size = k + !loop_free;
            a = transfer(g,size,loop_free,templates,rng);
            if (a.empty()) a = anneal(g,size,loop_free,steps,rng);
            if (!a.empty()) { no_loops = loop_free; break; }
        }
        std::cout << g.n << ' ' << k << ' ' << no_loops;
        for (int m : factors) std::cout << ' ' << m;
        std::cout << ':';
        std::sort(a.begin(),a.end());
        for (int x : a) std::cout << ' ' << x;
        std::cout << std::endl;
    }
}
