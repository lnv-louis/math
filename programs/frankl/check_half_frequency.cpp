// Enumerate only union-closed families with maximum frequency at most half.
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>

constexpr int max_width = 6;
using Mask = std::uint64_t;

struct Census {
    explicit Census(int width) : width(width), rows(1 << width) {
        for (int x = 0; x < rows; ++x) {
            for (int i = 0; i < width; ++i) {
                if (x & (1 << i)) {
                    contains[i] |= bit(x);
                }
            }
        }
    }

    static Mask bit(int x) {
        return Mask{1} << x;
    }

    void record(Mask family, int size) {
        if (!family) {
            return;
        }
        std::array<Mask, max_width> profiles{};
        std::array<int, max_width> blocks{};
        int block_count = 0;
        for (int i = 0; i < width; ++i) {
            const Mask profile = family & contains[i];
            if (profile) {
                int j = 0;
                while (j < block_count && profiles[j] != profile) {
                    ++j;
                }
                if (j == block_count) {
                    profiles[block_count++] = profile;
                }
                blocks[j] |= 1 << i;
            }
        }
        Mask cube = 1;
        for (int j = 0; j < block_count; ++j) {
            Mask member = cube;
            while (member) {
                cube |= bit(std::countr_zero(member) | blocks[j]);
                member &= member - 1;
            }
        }
        if (cube != family) {
            std::cerr << "Non-block-cube witness (family bitmask): " << family << '\n';
            std::exit(EXIT_FAILURE);
        }
        ++counts[size];
    }

    void visit(Mask family, Mask eligible, int size) {
        for (int i = 0; i < width; ++i) {
            const int present = std::popcount(family & contains[i]);
            const int can_avoid = std::popcount(eligible & ~contains[i]);
            if (2 * present > size + can_avoid) {
                return;
            }
        }
        if (!eligible) {
            record(family, size);
            return;
        }
        const int x = std::bit_width(eligible) - 1;
        eligible ^= bit(x);
        visit(family, eligible, size);
        family |= bit(x);
        Mask remaining = eligible;
        while (remaining) {
            const int y = std::countr_zero(remaining);
            if (!(family & bit(x | y))) {
                eligible ^= bit(y);
            }
            remaining &= remaining - 1;
        }
        visit(family, eligible, size + 1);
    }

    void run() {
        visit(0, ~Mask{0} >> (64 - rows), 0);
        std::array<int, max_width + 2> stirling{1};
        for (int points = 1; points <= width + 1; ++points) {
            for (int blocks = points; blocks >= 1; --blocks) {
                stirling[blocks] = blocks * stirling[blocks] + stirling[blocks - 1];
            }
            stirling[0] = 0;
        }
        std::array<int, 65> expected{};
        for (int blocks = 0; blocks <= width; ++blocks) {
            expected[1 << blocks] = stirling[blocks + 1];
        }
        if (counts != expected) {
            std::cerr << "Incorrect block cube counts for width " << width << '\n';
            std::exit(EXIT_FAILURE);
        }
        std::cout << width << ':';
        for (int size = 1; size <= rows; ++size) {
            if (counts[size]) {
                std::cout << ' ' << size << '=' << counts[size];
            }
        }
        std::cout << '\n';
    }

    const int width;
    const int rows;
    std::array<Mask, max_width> contains{};
    std::array<int, 65> counts{};
};

int main() {
    for (int width = 1; width <= max_width; ++width) {
        Census(width).run();
    }
}
