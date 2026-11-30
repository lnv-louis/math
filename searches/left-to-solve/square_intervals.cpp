#include <chrono>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using u64 = std::uint64_t;
using u128 = __uint128_t;

u64 powmod(u64 a, u64 d, u64 n) {
    u64 out = 1;
    for (; d; d >>= 1) {
        if (d & 1) out = static_cast<u128>(out) * a % n;
        a = static_cast<u128>(a) * a % n;
    }
    return out;
}

bool prime(u64 n) {
    if (n < 2) return false;
    for (u64 p : {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37})
        if (n % p == 0) return n == p;
    u64 d = n - 1;
    while (!(d & 1)) d >>= 1;
    // This witness set is deterministic for n < 2^64.
    for (u64 a : {2, 325, 9375, 28178, 450775, 9780504, 1795265022}) {
        if (a % n == 0) continue;
        u64 y = powmod(a % n, d, n);
        if (y == 1) continue;
        u64 t = d;
        while (y != n - 1 && t < (n - 1) / 2) {
            y = static_cast<u128>(y) * y % n;
            t <<= 1;
        }
        if (y != n - 1) return false;
    }
    return true;
}

std::vector<unsigned> totients(unsigned last) {
    std::vector<unsigned> phi(last + 1);
    for (unsigned i = 1; i <= last; ++i) phi[i] = i;
    for (unsigned p = 2; p <= last; ++p)
        if (phi[p] == p)
            for (unsigned i = p; i <= last; i += p) phi[i] -= phi[i] / p;
    return phi;
}

u64 first_gap(u64 n, u64 maximum) {
    if (n == 1) return maximum ? 1 : 0;
    const u64 square = n * n;
    for (u64 d = n % 2 ? 2 : 1; d <= maximum; d += 2)
        if (prime(square + d)) return d;
    return 0;
}

void self_test() {
    for (u64 n = 0; n <= 100'000; ++n) {
        bool expected = n >= 2;
        for (u64 d = 2; d * d <= n && expected; ++d) expected = n % d != 0;
        if (prime(n) != expected) throw std::logic_error("primality mismatch");
    }
    const auto phi = totients(8);
    const std::vector<unsigned> expected = {0, 1, 1, 2, 2, 4, 2, 6, 4};
    if (phi != expected || first_gap(1, 2) != 1 || first_gap(7, 7) != 4 || first_gap(7, 3) != 0)
        throw std::logic_error("totient or gap mismatch");
    std::cout << "self-test: primality matches trial division through 100000; small totients and gaps match\n";
}

int main(int argc, char **argv) {
    if (argc == 2 && std::string(argv[1]) == "--self-test") {
        self_test();
        return 0;
    }
    if (argc != 2) {
        std::cerr << "usage: square_intervals last-n\n";
        return 2;
    }
    const u64 last = std::stoull(argv[1]);
    if (!last || last > 100'000'000) return 2;
    const auto start = std::chrono::steady_clock::now();
    const auto phi = totients(last);
    u64 closest = 0, largest_gap = 0;
    for (u64 n = 1; n <= last; ++n) {
        const u64 gap = first_gap(n, 1 + phi[n]);
        if (!gap) {
            std::cout << "counterexample n=" << n << " phi=" << phi[n] << '\n';
            return 1;
        }
        if (n > 1 && (!closest || gap * (1 + phi[closest]) > largest_gap * (1 + phi[n]))) {
            closest = n;
            largest_gap = gap;
        }
    }
    const auto seconds = std::chrono::duration<double>(std::chrono::steady_clock::now() - start);
    std::cout << "n=1.." << last << " no counterexample";
    if (closest)
        std::cout << "; closest n>1: n=" << closest << " gap=" << largest_gap << " bound=" << 1 + phi[closest];
    std::cout << " seconds=" << seconds.count() << '\n';
}
