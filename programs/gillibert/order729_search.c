#include <stdint.h>

struct seen {
    uint64_t lo, hi;
};

struct search {
    int width, depth;
    const uint16_t *moves;
    const uint8_t *cosets;
    uint8_t *word;
    uint64_t allowed;
    uint32_t rng;
    int budget;
};

static int contains(struct seen seen, unsigned coset)
{
    return coset < 64 ? (seen.lo >> coset) & 1 : (seen.hi >> (coset - 64)) & 1;
}

static struct seen insert(struct seen seen, unsigned coset)
{
    if (coset < 64)
        seen.lo |= UINT64_C(1) << coset;
    else
        seen.hi |= UINT64_C(1) << (coset - 64);
    return seen;
}

static uint32_t random_word(struct search *s)
{
    s->rng ^= s->rng << 13;
    s->rng ^= s->rng >> 17;
    s->rng ^= s->rng << 5;
    return s->rng;
}

static int visit(struct search *s, int x, struct seen seen, int depth)
{
    if (depth == s->depth)
        return 1;
    if (s->budget-- <= 0)
        return -1;
    const uint16_t *row = s->moves + x * s->width;
    uint8_t choices[54];
    int len = 0;
    for (uint64_t scan = s->allowed; scan; scan &= scan - 1) {
        int j = __builtin_ctzll(scan);
        if (!contains(seen, s->cosets[row[j]]))
            choices[len++] = j;
    }
    while (len) {
        int pick = random_word(s) % len;
        int j = choices[pick], y = row[j];
        choices[pick] = choices[--len];
        s->word[depth] = j;
        int result = visit(s, y, insert(seen, s->cosets[y]), depth + 1);
        if (result)
            return result;
    }
    return 0;
}

int order729_sweep(int width, int depth, const uint16_t *moves, const uint8_t *cosets,
                   uint8_t *word, uint64_t allowed, int budget, uint32_t seed)
{
    struct search s = {width, depth, moves, cosets, word, allowed, seed, budget};
    return visit(&s, 0, insert((struct seen){0, 0}, cosets[0]), 0);
}
