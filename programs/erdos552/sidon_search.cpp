#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <random>
#include <string>
#include <utility>
#include <vector>

using Marks = std::vector<int>;
using RNG = std::mt19937;

struct Group {
    Marks factors, stride, coset;
    int n = 1, cosets = 1;
    std::vector<std::vector<uint16_t>> distance;

    explicit Group(const Marks& factors) : factors(factors) {
        for (int m : factors) {
            stride.push_back(n);
            n *= m;
            cosets *= 1 + (m%2 == 0);
        }
        for (int x = 0; x < n; ++x) {
            int c = 0;
            for (size_t i = 0; i < factors.size(); ++i)
                if (factors[i]%2 == 0) c = 2*c + (x/stride[i])%2;
            coset.push_back(c);
        }
        distance.resize(n, std::vector<uint16_t>(n));
        for (int x = 0; x < n; ++x)
            for (int y = x+1; y < n; ++y) {
                int d = 0, e = 0;
                for (size_t i = 0; i < factors.size(); ++i) {
                    int m = factors[i], s = stride[i];
                    int a = (m + (x/s)%m - (y/s)%m)%m;
                    d += a*s;
                    e += ((m-a)%m)*s;
                }
                distance[x][y] = distance[y][x] = d == e ? 0 : std::min(d,e);
            }
    }

    int translate(int x, int y) const {
        int z = 0;
        for (size_t i = 0; i < factors.size(); ++i) {
            int m = factors[i], s = stride[i];
            z += s*(((x/s)%m + (y/s)%m)%m);
        }
        return z;
    }

    int bound() const {
        int k = 1;
        while ((k+1)*k <= n-cosets) ++k;
        return k;
    }
};

struct Set {
    const Group& g;
    Marks marks;
    std::vector<bool> used;

    explicit Set(const Group& g) : g(g), used(g.n) { used[0] = true; }

    bool add(int x) {
        for (int j = 0; j < int(marks.size()); ++j) {
            int d = g.distance[x][marks[j]];
            if (used[d]) {
                while (j--) used[g.distance[x][marks[j]]] = false;
                return false;
            }
            used[d] = true;
        }
        marks.push_back(x);
        return true;
    }

    void pop() {
        int x = marks.back();
        marks.pop_back();
        for (int y : marks) used[g.distance[x][y]] = false;
    }
};

Marks exact(const Group& g, int k, int missing = -1) {
    Set set(g);
    set.add(0);
    auto search = [&](auto& self, int start) -> bool {
        if (int(set.marks.size()) == k) return true;
        for (int x = start; x <= g.n - (k-int(set.marks.size())); ++x) {
            if (g.coset[x] == missing || !set.add(x)) continue;
            if (self(self,x+1)) return true;
            set.pop();
        }
        return false;
    };
    return search(search,1) ? set.marks : Marks{};
}

std::vector<Marks> types(int n, int divisor = 1) {
    std::vector<Marks> out;
    for (int m = std::max(2,divisor); m <= n; m += divisor) {
        if (n%m) continue;
        if (m == n) out.push_back({m});
        else for (auto suffix : types(n/m,m)) {
            suffix.insert(suffix.begin(),m);
            out.push_back(suffix);
        }
    }
    return out;
}

int digit_sum(int a, int b, int p, int order) {
    int s = 0;
    for (int m = 1; m < order; m *= p)
        s += m*(((a/m)%p + (b/m)%p)%p);
    return s;
}

std::vector<int> powers(int p, int order) {
    for (int poly = 1; poly < order; ++poly) {
        if (poly%p == 0) continue;
        std::vector<int> orbit;
        int x = 1;
        do {
            orbit.push_back(x);
            int lead = x/(order/p);
            x = x*p%order;
            if (p == 2) {
                if (lead) x ^= poly;
            } else if (lead) {
                for (int m = 1; m < order; m *= p) {
                    int digit = (x/m)%p;
                    int changed = (digit+p*p-lead*((poly/m)%p))%p;
                    x += m*(changed-digit);
                }
            }
        } while (x != 1);
        if (int(orbit.size()) == order-1) return orbit;
    }
    return {};
}

std::vector<std::pair<int,Marks>> cyclic_seeds(int target) {
    std::vector<std::pair<int,Marks>> out;
    int root = int(std::sqrt(target));
    for (int q = std::max(3,root-5); q <= root+5; ++q) {
        int p = 2;
        while (q%p) ++p;
        int r = q;
        while (r%p == 0) r /= p;
        if (r != 1) continue;
        auto bose = powers(p,q*q);
        auto singer = powers(p,q*q*q);
        Marks logs(q*q);
        for (int i = 0; i < int(bose.size()); ++i) logs[bose[i]] = i;
        Marks marks;
        for (int i = 0; i < q*q-1; i += q+1)
            marks.push_back(logs[digit_sum(p,bose[i],p,q*q)]);
        marks.push_back(logs[p]);
        out.emplace_back(q*q-1,marks);
        marks.clear();
        int m = q*q+q+1, order = int(singer.size());
        for (int i = 0; i < m; ++i) {
            int trace = digit_sum(singer[i],singer[i*q%order],p,q*q*q);
            if (digit_sum(trace,singer[i*q*q%order],p,q*q*q) == 0) marks.push_back(i);
        }
        out.emplace_back(m,marks);
        if (p != q) continue;
        auto field = powers(p,p);
        marks.clear();
        for (int i = 0; i < p-1; ++i) {
            int x = i;
            while (x%p != field[i]) x += p-1;
            marks.push_back(x);
        }
        out.emplace_back(p*(p-1),marks);
    }
    return out;
}

Marks heuristic(const Group& g, int steps, RNG& rng) {
    Marks best, order(g.n), current;
    std::iota(order.begin(),order.end(),0);
    auto consider = [&](Set& set) {
        if (set.marks.size() > best.size()) best = set.marks;
    };
    if (g.factors.size() == 1) {
        for (const auto& [m, marks] : cyclic_seeds(g.n)) {
            for (int trial = 0; trial < 60; ++trial) {
                int u = rng()%m;
                if (std::gcd(u,m) != 1) continue;
                for (int origin : marks) {
                    Marks candidates;
                    for (int x : marks) candidates.push_back(((x-origin+m)*u%m)%g.n);
                    std::shuffle(candidates.begin(),candidates.end(),rng);
                    Set set(g);
                    for (int x : candidates) set.add(x);
                    consider(set);
                }
            }
        }
    } else if (g.factors.size() == 2) {
        const auto [a,b] = std::array{g.factors[0],g.factors[1]};
        for (int p = std::max(3,a-5); p <= a+5; ++p) {
            bool prime = true;
            for (int t = 2; t*t <= p; ++t) if (p%t==0) prime = false;
            if (!prime) continue;
            for (int y0 = 0; y0 < p; ++y0) {
                Marks candidates;
                for (int x = 0; x < p; ++x) candidates.push_back(x%a+a*((x*x+y0)%p%b));
                for (int trial = 0; trial < 20; ++trial) {
                    std::shuffle(candidates.begin(),candidates.end(),rng);
                    Set set(g);
                    for (int x : candidates) set.add(x);
                    consider(set);
                }
            }
        }
    }
    current = best;
    for (int iter = 0; iter < steps && int(best.size()) < g.bound(); ++iter) {
        if (iter%71 == 0) current = best;
        Set set(g);
        std::shuffle(current.begin(),current.end(),rng);
        int keep = std::max(0,int(current.size())-1-int(rng()%5));
        if (iter%19 == 0) keep = 0;
        for (int i = 0; i < keep; ++i) set.add(current[i]);
        std::shuffle(order.begin(),order.end(),rng);
        for (int x : order) set.add(x);
        consider(set);
        if (set.marks.size()+1 >= current.size() || iter%9 == 0) current = set.marks;
    }
    return best;
}

int main(int argc, char** argv) {
    if (argc < 4) return 2;
    std::string mode(argv[1]);
    if (mode != "exact" && mode != "gap") return 2;
    int lo = std::stoi(argv[2]), hi = std::stoi(argv[3]);
    int steps = argc > 4 ? std::stoi(argv[4]) : 2000;
    const Marks gaps{196,225,576,1156,1225,1296};
    std::cout << "N,group,size,degree,upper,status,marks\n";
    RNG rng(552);
    for (int n = lo; n <= hi; ++n) {
        if (mode == "gap" && std::find(gaps.begin(),gaps.end(),n) == gaps.end()) continue;
        for (const auto& factors : types(n)) {
            int root = int(std::sqrt(n));
            if (mode == "gap" && factors.size() != 1 && factors != Marks{root,root}) continue;
            Group g(factors);
            Marks best;
            if (mode == "exact") {
                for (int k = g.bound(); k > 0 && best.empty(); --k) best = exact(g,k);
                for (int c = 1; c < g.cosets; ++c) {
                    auto candidate = exact(g,int(best.size()),c);
                    if (!candidate.empty()) best = candidate;
                }
            } else best = heuristic(g,steps,rng);
            std::vector<bool> covered(g.cosets);
            for (int x : best) covered[g.coset[x]] = true;
            int missing = int(std::find(covered.begin(),covered.end(),false)-covered.begin());
            bool loop_free = missing < g.cosets;
            if (loop_free) {
                int shift = int(std::find(g.coset.begin(),g.coset.end(),missing)-g.coset.begin());
                for (int &x : best) x = g.translate(x,shift);
            }
            std::sort(best.begin(),best.end());
            std::cout << n << ',';
            for (size_t i = 0; i < factors.size(); ++i) std::cout << (i ? "x" : "") << factors[i];
            std::cout << ',' << best.size() << ',' << best.size()-!loop_free << ','
                      << g.bound() << ',' << (mode == "exact" || int(best.size()) == g.bound()
                                               ? "exact" : "lower") << ',';
            for (size_t i = 0; i < best.size(); ++i) std::cout << (i ? " " : "") << best[i];
            std::cout << std::endl;
        }
    }
}
