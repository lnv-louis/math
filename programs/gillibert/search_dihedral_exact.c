#include <stdint.h>
#include <stddef.h>
#include <string.h>

struct search {
    int n, k;
    const int *colors;
    uint64_t by_color[64][64];
    int remaining[64];
    int *path;
    uint64_t ends;
    uint64_t budget;
    uint32_t rng;
    int bounded;
};

static uint32_t random_word(struct search *s)
{
    s->rng ^= s->rng << 13;
    s->rng ^= s->rng >> 17;
    s->rng ^= s->rng << 5;
    return s->rng;
}

static int visit(struct search *s, uint64_t unseen, int u, int depth)
{
    s->path[depth] = u;
    if (!unseen)
        return (s->ends >> u) & 1;
    if (s->bounded && s->budget-- == 0)
        return -1;

    uint64_t live = unseen | (UINT64_C(1) << u);
    uint64_t usable[64] = {0};
    for (int c = 0; c < s->k; ++c) {
        int need = s->remaining[c];
        if (!need)
            continue;
        int incidence = 0;
        for (uint64_t scan = live; scan; scan &= scan - 1) {
            int v = __builtin_ctzll(scan);
            uint64_t edges = s->by_color[v][c] & live;
            usable[v] |= edges;
            int degree = __builtin_popcountll(edges);
            int cap = v == u ? 1 : 2;
            incidence += degree < cap ? degree : cap;
        }
        if (incidence < 2 * need)
            return 0;
    }
    int leaves = 0;
    for (uint64_t scan = unseen; scan; scan &= scan - 1) {
        uint64_t edges = usable[__builtin_ctzll(scan)];
        if (!edges)
            return 0;
        if ((edges & (edges - 1)) == 0 && ++leaves > 1)
            return 0;
    }

    uint64_t choices = usable[u];
    while (choices) {
        int next = -1, best = 65;
        uint32_t best_tie = 0;
        for (uint64_t scan = choices; scan; scan &= scan - 1) {
            int v = __builtin_ctzll(scan);
            int degree = __builtin_popcountll(usable[v] & unseen);
            uint32_t tie = random_word(s);
            if (degree < best || (degree == best && tie > best_tie)) {
                best = degree;
                best_tie = tie;
                next = v;
            }
        }
        uint64_t bit = UINT64_C(1) << next;
        int c = s->colors[u * s->n + next];
        --s->remaining[c];
        int result = visit(s, unseen ^ bit, next, depth + 1);
        ++s->remaining[c];
        if (result)
            return result;
        choices ^= bit;
    }
    return 0;
}

int path_with_profile_ends(int n, int k, const int *colors, const int *profile,
                           int *path, uint64_t budget, uint32_t seed, uint64_t ends)
{
    struct search s = {.n = n, .k = k, .colors = colors, .path = path,
                       .ends = ends,
                       .budget = budget, .bounded = budget != 0, .rng = seed};
    memcpy(s.remaining, profile, (size_t)k * sizeof(int));
    for (int u = 0; u < n; ++u)
        for (int v = 0; v < n; ++v) {
            int c = colors[u * n + v];
            if (c >= 0)
                s.by_color[u][c] |= UINT64_C(1) << v;
        }
    return visit(&s, (UINT64_MAX >> (64 - n)) ^ 1, 0, 0);
}

int path_with_profile(int n, int k, const int *colors, const int *profile,
                      int *path, uint64_t budget, uint32_t seed)
{
    return path_with_profile_ends(n, k, colors, profile, path, budget, seed, UINT64_MAX);
}
