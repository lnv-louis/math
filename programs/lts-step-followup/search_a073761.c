// Exhaustive search for primes p < N with 10 | ord_p(10), index m = (p-1)/ord >= MINM,
// whose period of 1/p has equidistributed digits.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <inttypes.h>
#include <string.h>
#include <math.h>
#include <omp.h>

static uint64_t powmod(uint64_t b, uint64_t e, uint64_t m) {
  uint64_t r = 1 % m; b %= m;
  while (e) { if (e & 1) r = r * b % m; b = b * b % m; e >>= 1; }
  return r;
}

#define S 8
// counts digits floor(10h/p) for h = 10^i mod p, 0 <= i < len, starting at h0.
static void count_run(uint64_t p, double invp, uint64_t h0, uint64_t len, uint64_t *cnt) {
  for (uint64_t i = 0; i < len; i++) {
    uint64_t t = 10 * h0;
    uint64_t q = (uint64_t)((double)t * invp);
    int64_t r = (int64_t)(t - q * p);
    if (r < 0) { q--; r += p; } else if ((uint64_t)r >= p) { q++; r -= p; }
    cnt[q]++; h0 = (uint64_t)r;
  }
}

// returns 1 if equidistributed; fills full counts N[10]
static int check(uint64_t p, uint64_t d, uint64_t N[10]) {
  double invp = 1.0 / (double)p;
  uint64_t half = d / 2;  // -1 = 10^(d/2) in H, h -> p-h maps digit j -> 9-j
  uint64_t cnt[S][16]; memset(cnt, 0, sizeof cnt);
  uint64_t h[S], len[S];
  uint64_t chunk = half / S;
  for (int s = 0; s < S; s++) {
    uint64_t st = s * chunk;
    len[s] = (s == S - 1) ? half - st : chunk;
    h[s] = powmod(10, st, p);
  }
  // interleaved strands
  uint64_t mn = len[0];
  for (uint64_t i = 0; i < mn; i++) {
    for (int s = 0; s < S; s++) {
      uint64_t t = 10 * h[s];
      uint64_t q = (uint64_t)((double)t * invp);
      int64_t r = (int64_t)(t - q * p);
      if (r < 0) { q--; r += p; } else if ((uint64_t)r >= p) { q++; r -= p; }
      cnt[s][q]++; h[s] = (uint64_t)r;
    }
  }
  for (int s = 0; s < S; s++) if (len[s] > mn) count_run(p, invp, h[s], len[s] - mn, cnt[s]);
  uint64_t half_c[10] = {0};
  for (int s = 0; s < S; s++) for (int j = 0; j < 10; j++) half_c[j] += cnt[s][j];
  int ok = 1;
  for (int j = 0; j < 10; j++) { N[j] = half_c[j] + half_c[9 - j]; if (10 * N[j] != d) ok = 0; }
  return ok;
}

static uint64_t digit_pair(unsigned digit) {
  if (digit == 0 || digit == 4 || digit == 5 || digit == 9) return 1;
  if (digit == 1 || digit == 3 || digit == 6 || digit == 8) return UINT64_C(1) << 32;
  return 0;
}

// Advance nine decimal places at once; the remainder product fits in 64 bits.
static uint64_t count_pairs(uint64_t p, uint64_t half, const uint64_t table[1000]) {
  uint64_t inv = (uint64_t)(((unsigned __int128)1 << 64) / p);
  uint64_t h = 1, count = 0;
  for (; half >= 9; half -= 9) {
    uint64_t t = h * UINT64_C(1000000000);
    uint64_t q = (uint64_t)(((unsigned __int128)t * inv) >> 64);
    h = t - q * p;
    // The reciprocal was rounded down, so q is at most one too small.
    uint64_t carry = h >= p;
    q += carry;
    h -= carry * p;
    unsigned block = (unsigned)q;
    unsigned hi = block / 1000000;
    unsigned mid = block / 1000;
    count += table[hi] + table[mid - 1000 * hi] + table[block - 1000 * mid];
  }
  for (; half; half--) {
    unsigned digit = (unsigned)(10 * h / p);
    count += digit_pair(digit);
    h = 10 * h - digit * p;
  }
  return count;
}

int main(int argc, char **argv) {
  if (argc < 5 || argc > 6) {
    fprintf(stderr, "usage: %s lo hi min_index max_index [parts|list|two-in-certificate]\n", argv[0]);
    return 2;
  }
  uint64_t LO = strtoull(argv[1], 0, 10), HI = strtoull(argv[2], 0, 10);
  int MINM = atoi(argv[3]), MAXM = atoi(argv[4]);  // index range to check
  int parts = argc > 5 && strcmp(argv[5], "parts") == 0;
  int cert = argc > 5 && strcmp(argv[5], "two-in-certificate") == 0;
  int listall = argc > 5 && !parts && !cert;  // print every equidistributed prime (any index)
  if (LO >= HI || (cert && HI > UINT64_C(1000000000))) {
    fprintf(stderr, "require lo < hi (and hi <= 1000000000 in certificate mode)\n");
    return 2;
  }
  uint64_t table[1000];
  for (unsigned i = 0; i < 1000; i++)
    table[i] = digit_pair(i / 100) + digit_pair(i / 10 % 10) + digit_pair(i % 10);
  uint64_t sq = (uint64_t)sqrt((double)HI) + 2;
  char *comp = calloc(sq + 1, 1);
  uint64_t *sp = malloc(sizeof(uint64_t) * (sq + 1)); int ns = 0;
  for (uint64_t i = 2; i <= sq; i++) if (!comp[i]) { sp[ns++] = i; for (uint64_t j = i * i; j <= sq; j += i) comp[j] = 1; }
  const uint64_t SEG = 1 << 22;
  uint64_t nprime = 0, ncand = 0, nchecked = 0, steps = 0, found = 0;
  uint64_t mod5_only = 0, parity_only = 0, both = 0;
  uint64_t cubic_two_in = 0, cubic_two_out = 0;
  uint64_t byidx[64] = {0};
  for (uint64_t base = LO; base < HI; base += SEG) {
    uint64_t top = base + SEG < HI ? base + SEG : HI;
    char *seg = calloc(top - base, 1);
    for (int k = 0; k < ns; k++) {
      uint64_t q = sp[k]; if (q * q >= top) break;
      uint64_t st = (base + q - 1) / q * q; if (st < q * q) st = q * q;
      for (uint64_t j = st; j < top; j += q) seg[j - base] = 1;
    }
    uint64_t *ps = malloc(sizeof(uint64_t) * (top - base) / 4 + 64); uint64_t np = 0;
    for (uint64_t n = base; n < top; n++) if (n >= 2 && !seg[n - base]) { nprime++; if (n % 10 == 1) ps[np++] = n; }
    free(seg);
    uint64_t *orders = cert ? calloc(np, sizeof *orders) : NULL;
    uint64_t *counts = cert ? malloc(np * sizeof *counts) : NULL;
    if (cert && np && (!orders || !counts)) return 2;
    #pragma omp parallel for schedule(dynamic, 1) reduction(+:ncand,nchecked,steps,found,mod5_only,parity_only,both,cubic_two_in,cubic_two_out)
    for (uint64_t t = 0; t < np; t++) {
      uint64_t p = ps[t], d = p - 1, x = p - 1;
      uint64_t f[32]; int nf = 0;
      for (int k = 0; k < ns && sp[k] * sp[k] <= x; k++) if (x % sp[k] == 0) { f[nf++] = sp[k]; while (x % sp[k] == 0) x /= sp[k]; }
      if (x > 1) f[nf++] = x;
      for (int k = 0; k < nf; k++) while (d % f[k] == 0 && powmod(10, d / f[k], p) == 1) d /= f[k];
      if (d % 10) continue;
      ncand++;
      uint64_t m = (p - 1) / d;
      #pragma omp atomic
      byidx[m < 63 ? m : 63]++;
      if ((int64_t)m < MINM || (int64_t)m > MAXM) continue;
      if (cert) {
        if (powmod(2, d, p) != 1) continue;
        orders[t] = d;
        counts[t] = count_pairs(p, d / 2, table);
        nchecked++;
        steps += d / 2;
        // Both unions of digit classes have four members, and each is reflection-invariant.
        if ((uint32_t)counts[t] == d / 5 && counts[t] >> 32 == d / 5) found++;
        continue;
      }
      uint64_t N[10];
      int ok = check(p, d, N);
      nchecked++; steps += d / 2;
      if (parts) {
        // N counts digits. A remainder in class a corresponds to digit -a mod 10.
        uint64_t A = N[0], B = N[8], C = N[7], D = N[6], E = N[5];
        int mod5 = A + E == d / 5 && B + D == d / 5 && 2 * C == d / 5;
        int parity = A == E && B == D;
        if ((mod5 && parity) != ok) abort();
        if (mod5 && !parity) {
          mod5_only++;
          #pragma omp critical
          printf("MOD5_ONLY p=%lu d=%lu m=%lu A=%lu B=%lu C=%lu D=%lu E=%lu\n", p, d, m, A, B, C, D, E);
        } else if (parity && !mod5) {
          parity_only++;
          #pragma omp critical
          printf("PARITY_ONLY p=%lu d=%lu m=%lu A=%lu B=%lu C=%lu D=%lu E=%lu\n", p, d, m, A, B, C, D, E);
        } else if (mod5 && parity) {
          both++;
        }
        if (m == 3) {
          if (powmod(2, d, p) == 1) cubic_two_in++;
          else cubic_two_out++;
        }
      }
      if (ok) {
        if (m != 1) { found++;
          #pragma omp critical
          { printf("FOUND p=%lu d=%lu m=%lu\n", p, d, m); fflush(stdout); } }
        else if (listall) {
          #pragma omp critical
          printf("EQ %lu\n", p);
        }
      } else if (m == 1) {
        #pragma omp critical
        { printf("ERROR primitive root not equidistributed p=%lu\n", p); fflush(stdout); }
      }
    }
    if (cert) {
      for (uint64_t t = 0; t < np; t++) if (orders[t])
        printf("%" PRIu64 " %" PRIu64 " %" PRIu32 " %" PRIu64 "\n",
               ps[t], orders[t], (uint32_t)counts[t], counts[t] >> 32);
      free(orders);
      free(counts);
    }
    free(ps);
  }
  if (cert) {
    fprintf(stderr, "RANGE [%" PRIu64 ",%" PRIu64 ") primes=%" PRIu64
            " cand(10|ord)=%" PRIu64 " checked(two in H, m in [%d,%d])=%" PRIu64
            " steps=%" PRIu64 " survivors=%" PRIu64 "\n",
            LO, HI, nprime, ncand, MINM, MAXM, nchecked, steps, found);
    return fflush(stdout) == EOF || ferror(stdout);
  }
  printf("RANGE [%lu,%lu) primes=%lu cand(10|ord)=%lu checked(m in [%d,%d])=%lu steps=%lu counterexamples=%lu\n",
         LO, HI, nprime, ncand, MINM, MAXM, nchecked, steps, found);
  printf("index histogram among candidates:");
  for (int i = 1; i < 64; i++) if (byidx[i]) printf(" %d:%lu", i, byidx[i]);
  printf("\n");
  if (parts) {
    printf("PARTS mod5_only=%lu parity_only=%lu both=%lu neither=%lu\n",
           mod5_only, parity_only, both, nchecked - mod5_only - parity_only - both);
    printf("INDEX3 two_in_subgroup=%lu two_outside_subgroup=%lu\n", cubic_two_in, cubic_two_out);
  }
  return 0;
}
