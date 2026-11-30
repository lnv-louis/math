#include <algorithm>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>

using u64 = std::uint64_t;

template <typename Visitor>
void primes_through(u64 limit, Visitor visit) {
    if (limit < 2 || !visit(2)) return;
    std::vector<u64> base;
    for (u64 n = 3; n <= limit / n; n += 2) {
        bool prime = true;
        for (u64 p : base) {
            if (p > n / p) break;
            if (n % p == 0) {
                prime = false;
                break;
            }
        }
        if (prime) base.push_back(n);
    }
    constexpr u64 block = 1 << 18;
    std::vector<bool> composite(block);
    for (u64 low = 3; low <= limit; low += 2 * block) {
        const u64 size = std::min(block, (limit - low) / 2 + 1);
        const u64 high = low + 2 * (size - 1);
        std::fill(composite.begin(), composite.begin() + size, false);
        for (u64 p : base) {
            if (p * p > high) break;
            u64 start = std::max(p * p, (low + p - 1) / p * p);
            if (start % 2 == 0) start += p;
            for (u64 i = (start - low) / 2; i < size; i += p)
                composite[i] = true;
        }
        for (u64 i = 0; i < size; ++i)
            if (!composite[i] && !visit(low + 2 * i)) return;
    }
}

struct Mode {
    u64 value = 0;
    u64 count = 0;
};

struct Census {
    u64 older = 0, previous = 0, prefix = 0;
    std::unordered_map<u64, u64> counts;
    Mode multiple, other;

    void feed(u64 p) {
        if (older) {
            // (p - older)(p - previous) ≡ older * previous (mod p).
            const auto product = static_cast<__uint128_t>(p - older) * (p - previous);
            const u64 value = product < p ? product : product % p;
            const u64 count = ++counts[value];
            Mode &mode = value % 120 == 0 ? multiple : other;
            if (count > mode.count) mode = {value, count};
            ++prefix;
        }
        older = previous;
        previous = p;
    }
};

void self_test() {
    std::vector<u64> primes;
    Census census;
    primes_through(1'050'000, [&](u64 p) {
        primes.push_back(p);
        census.feed(p);
        return true;
    });
    std::unordered_map<u64, u64> expected;
    std::size_t i = 0;
    for (u64 n = 2; n <= 1'050'000; ++n) {
        bool prime = true;
        for (u64 d = 2; d * d <= n && prime; ++d) prime = n % d != 0;
        if (prime) {
            if (i >= primes.size() || primes[i] != n) throw std::logic_error("sieve mismatch");
            if (i >= 2) ++expected[primes[i - 2] * primes[i - 1] % n];
            ++i;
        }
    }
    if (i != primes.size() || expected != census.counts)
        throw std::logic_error("histogram mismatch");
    for (const auto &[value, count] : expected) {
        const Mode mode = value % 120 == 0 ? census.multiple : census.other;
        if (mode.count < count || expected.at(mode.value) != mode.count ||
            (mode.value % 120 == 0) != (value % 120 == 0))
            throw std::logic_error("mode mismatch");
    }
    std::cout << "self-test: " << census.prefix << " terms match trial division and direct products\n";
}

int main(int argc, char **argv) {
    if (argc == 2 && std::string(argv[1]) == "--self-test") {
        self_test();
        return 0;
    }
    if (argc != 4) {
        std::cerr << "usage: prime_modes first-prefix last-prefix sieve-limit\n";
        return 2;
    }
    const u64 first = std::stoull(argv[1]), last = std::stoull(argv[2]), limit = std::stoull(argv[3]);
    if (!first || first > last || limit > (u64{1} << 40)) return 2;
    Census census;
    u64 closest = 0, margin = std::numeric_limits<u64>::max();
    bool hit = false;
    const auto start = std::chrono::steady_clock::now();
    primes_through(limit, [&](u64 p) {
        census.feed(p);
        if (census.prefix < first) return true;
        if (census.other.count && census.other.count >= census.multiple.count) {
            hit = true;
        } else if (census.multiple.count - census.other.count < margin) {
            closest = census.prefix;
            margin = census.multiple.count - census.other.count;
        }
        return !hit && census.prefix < last;
    });
    const auto seconds = std::chrono::duration<double>(std::chrono::steady_clock::now() - start);
    std::cout << "prefixes requested=" << first << ".." << last
              << " reached=" << census.prefix << " last_prime=" << census.previous << '\n'
              << "best multiple=" << census.multiple.value << ':' << census.multiple.count
              << " best other=" << census.other.value << ':' << census.other.count << '\n'
              << "closest prefix=" << closest << " margin=" << margin << '\n'
              << (hit ? "counterexample" : census.prefix == last ? "no counterexample" : "incomplete")
              << " seconds=" << seconds.count() << '\n';
    return hit ? 1 : census.prefix == last ? 0 : 2;
}
