// Seeded greedy lower bounds. Usage: search_products <width> <alphabet> <trials>.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <random>
#include <string>
#include <vector>

using Word = std::vector<int>;

static void block(const Word &a, const Word &b, int m, int j, int code,
                  std::vector<bool> &blocked) {
    if (j == static_cast<int>(a.size())) {
        blocked[code] = true;
    } else if (a[j] == b[j]) {
        block(a, b, m, j + 1, m * code + a[j], blocked);
    } else {
        for (int c = 0; c < m; ++c)
            if (c != a[j] && c != b[j])
                block(a, b, m, j + 1, m * code + c, blocked);
    }
}

static bool is_free(const std::vector<int> &family, const std::vector<Word> &words) {
    for (std::size_t i = 0; i < family.size(); ++i) {
        const auto &a = words[family[i]];
        for (std::size_t k = 0; k < i; ++k) {
            const auto &b = words[family[k]];
            for (std::size_t l = 0; l < k; ++l) {
                const auto &c = words[family[l]];
                bool witness = false;
                for (std::size_t j = 0; j < a.size(); ++j) {
                    int equalities = (a[j] == b[j]) + (a[j] == c[j]) + (b[j] == c[j]);
                    witness |= equalities == 1;
                }
                if (!witness)
                    return false;
            }
        }
    }
    return true;
}

int main(int argc, char **argv) {
    if (argc != 4)
        return 2;
    const int n = std::stoi(argv[1]), m = std::stoi(argv[2]), trials = std::stoi(argv[3]);
    if ((n != 4 && n != 5) || m < 4 || m > 9 || trials < 1)
        return 2;
    int size = 1;
    for (int j = 0; j < n; ++j)
        size *= m;
    std::vector<Word> words(size, Word(n));
    for (int i = 0; i < size; ++i)
        for (int j = n - 1, code = i; j >= 0; --j, code /= m)
            words[i][j] = code % m;

    const std::vector<Word> triples = {
        {0,0,0}, {0,2,3}, {1,1,3}, {1,2,1}, {1,2,2}, {1,3,3},
        {2,0,0}, {2,2,3}, {3,0,1}, {3,0,2}, {3,1,0}, {3,3,0}
    };
    std::vector<int> seed;
    for (int i = 0; i < size; ++i) {
        const Word prefix(words[i].begin(), words[i].begin() + 3);
        if (std::find(triples.begin(), triples.end(), prefix) != triples.end()
            && std::all_of(words[i].begin() + 3, words[i].end(), [](int c) { return c < 2; }))
            seed.push_back(i);
    }
    std::vector<int> order(size);
    std::iota(order.begin(), order.end(), 0);
    std::vector<int> best = seed, current = seed;
    std::mt19937 rng(5);
    for (int trial = 0; trial < trials; ++trial) {
        std::vector<int> initial = trial % 100 == 0 ? std::vector<int>{}
            : trial % 25 == 0 ? seed : trial % 10 == 0 ? best : current;
        std::shuffle(initial.begin(), initial.end(), rng);
        if (initial.size() > 1) {
            std::size_t max_remove = trial % 10 == 0 ? initial.size() : initial.size() / 4 + 1;
            initial.resize(initial.size() - 1 - rng() % max_remove);
        }
        std::vector<bool> blocked(size);
        std::vector<int> family;
        auto add = [&](int word) {
            if (blocked[word])
                return;
            for (int other : family)
                block(words[word], words[other], m, 0, 0, blocked);
            blocked[word] = true;
            family.push_back(word);
        };
        for (int i : initial)
            add(i);
        std::shuffle(order.begin(), order.end(), rng);
        for (int i : order)
            add(i);
        if (family.size() > best.size())
            best = family;
        if (family.size() >= current.size() || trial % 25 == 0)
            current = family;
    }
    std::sort(best.begin(), best.end());
    if (std::adjacent_find(best.begin(), best.end()) != best.end() || !is_free(best, words))
        return 1;
    std::cout << "n=" << n << " m=" << m << ": verified " << best.size() << " words\n";
    for (int i : best) {
        for (int c : words[i])
            std::cout << c;
        std::cout << ' ';
    }
    std::cout << '\n';
}
