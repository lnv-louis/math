/* F13: trace types of all nonempty union-closed families K on an m-set
 * (m <= 6) that are closed under union with every set of B.
 *
 * Usage: check_tight_trace_types m cap B... -- A...
 * A type is (|K|, counts of each point, consistent), where consistent means
 * K contains every set of B and no set of A.  Output: weights w in
 * {0..3}^m of least total with sum_{S in K} (2 w(S) - w(V)) >= 0 on every
 * type and > 0 on every consistent type, or "none".  Exit status 3 if more
 * than cap families exist.
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static int m, nsub, order[64], nB;
static uint64_t Bmask, Amask, cap, leaves;
static int Bsets[64];
#define HASH (1u << 22)
static uint64_t table[HASH];
static unsigned char used[HASH];

static void record(uint64_t K) {
    uint64_t key = 0;
    int n = __builtin_popcountll(K);
    for (int i = 0; i < m; i++) {
        int c = 0;
        for (int s = 0; s < nsub; s++)
            if ((K >> s & 1) && (s >> i & 1)) c++;
        key = key << 7 | (uint64_t)c;
    }
    key = key << 7 | (uint64_t)n;
    key = key << 1 | (uint64_t)((K & Bmask) == Bmask && (K & Amask) == 0);
    uint32_t h = (uint32_t)((key * 0x9E3779B97F4A7C15ull) >> 42);
    while (used[h]) {
        if (table[h] == key) return;
        h = (h + 1) & (HASH - 1);
    }
    used[h] = 1;
    table[h] = key;
}

static void rec(int pos, uint64_t K) {
    if (pos == nsub) {
        if (K) {
            if (++leaves > cap) exit(3);
            record(K);
        }
        return;
    }
    int s = order[pos];
    rec(pos + 1, K);
    for (int j = 0; j < nB; j++) {
        int u = s | Bsets[j];
        if (u != s && !(K >> u & 1)) return;
    }
    for (uint64_t rest = K; rest; rest &= rest - 1) {
        int t = __builtin_ctzll(rest);
        if (!(K >> (s | t) & 1)) return;
    }
    rec(pos + 1, K | 1ull << s);
}

int main(int argc, char **argv) {
    m = atoi(argv[1]);
    cap = strtoull(argv[2], 0, 10);
    nsub = 1 << m;
    int k = 3;
    for (; k < argc && strcmp(argv[k], "--"); k++) {
        Bsets[nB++] = atoi(argv[k]);
        Bmask |= 1ull << atoi(argv[k]);
    }
    for (k++; k < argc; k++) Amask |= 1ull << atoi(argv[k]);
    int n = 0;
    for (int size = m; size >= 0; size--)
        for (int s = 0; s < nsub; s++)
            if (__builtin_popcount(s) == size) order[n++] = s;
    rec(0, 0);
    /* Search weights w in {0..top}^m of least total with val >= 0 on every
     * type and val > 0 on every consistent type. */
    static int d[HASH][7];
    int nt = 0, top = 3;
    for (uint32_t h = 0; h < HASH; h++)
        if (used[h]) {
            uint64_t key = table[h];
            int cnt = key >> 1 & 127;
            for (int i = 0; i < m; i++)
                d[nt][i] = 2 * (int)(key >> (8 + 7 * (m - 1 - i)) & 127) - cnt;
            d[nt][6] = key & 1;
            nt++;
        }
    int best = -1, bestsum = 1 << 30, total = 1;
    for (int i = 0; i < m; i++) total *= top + 1;
    for (int code = 1; code < total; code++) {
        int w[6], sum = 0, c = code;
        for (int i = 0; i < m; i++) { w[i] = c % (top + 1); c /= top + 1; sum += w[i]; }
        if (sum >= bestsum) continue;
        int ok = 1;
        for (int t = 0; t < nt && ok; t++) {
            int v = 0;
            for (int i = 0; i < m; i++) v += w[i] * d[t][i];
            if (v < 0 || (v == 0 && d[t][6])) ok = 0;
        }
        if (ok) { best = code; bestsum = sum; }
    }
    if (best < 0) printf("none\n");
    else {
        for (int i = 0; i < m; i++) { printf("%d ", best % (top + 1)); best /= top + 1; }
        printf("\n");
    }
    fprintf(stderr, "%llu families\n", (unsigned long long)leaves);
    return 0;
}
