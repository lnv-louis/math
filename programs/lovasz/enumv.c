// Independent completeness check of inclusion-minimal generating sets up to Aut(G) and inversion.
// usage: enumv perm.txt aut.txt sets.txt [gid ...]   (no gid = all groups in sets file)
// For each group: rebuild G from permutations, verify Aut generators are automorphisms,
// BFS the Aut-orbits (on sets of inverse-classes) of the listed reps, then brute-force every
// irredundant generating set of inverse-classes and check it lies in exactly one listed orbit.
// gid given as negative number: count only (no orbit hash), with per-#involution breakdown.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#define MAXN 170
#define MAXD 200
#define MAXA 64
typedef struct { uint64_t w[3]; } bs;
static int n, deg, perm[MAXN][MAXD], mul[MAXN][MAXN], inv_[MAXN], crep[MAXN];
static int na, aut[MAXA][MAXN];
static int ncl, cl[MAXN];
static long long cnt[10], cntinv[10][10], found[10], notfound;
static int hashmode, isinv[MAXN];
#define HBITS 24
#define HSIZE (1u<<HBITS)
static uint64_t *htab;
static int *hrep; // which listed rep's orbit

static inline int has(const bs *b, int x) { return (b->w[x>>6] >> (x&63)) & 1; }
static inline void add(bs *b, int x) { b->w[x>>6] |= 1ull << (x&63); }

// closure <gens>; if target>=0 stop early returning 1 when target reached; else returns size
static int closure(const int *g, int k, int target, bs *out) {
  int q[MAXN], h = 0, t = 0; bs b = {{0,0,0}};
  add(&b, 0); q[t++] = 0;
  if (target == 0) return 1;
  while (h < t) {
    int x = q[h++];
    for (int i = 0; i < k; i++) {
      int y = mul[x][g[i]];
      if (!has(&b, y)) { add(&b, y); q[t++] = y; if (y == target) return 1; }
    }
  }
  if (out) *out = b;
  return target >= 0 ? 0 : t;
}

static uint64_t key_of(int *s, int k) { // sorted class reps, 8 bits each, plus length
  int a[8]; memcpy(a, s, k*sizeof(int));
  for (int i = 1; i < k; i++) { int v = a[i], j = i-1; while (j >= 0 && a[j] > v) { a[j+1] = a[j]; j--; } a[j+1] = v; }
  uint64_t key = k;
  for (int i = 0; i < k; i++) key = (key << 8) | (uint64_t)(a[i] + 1);
  return key;
}
static uint64_t hmix(uint64_t x) { x ^= x >> 33; x *= 0xff51afd7ed558ccdULL; x ^= x >> 33; x *= 0xc4ceb9fe1a85ec53ULL; x ^= x >> 33; return x; }
// returns slot; *isnew set if inserted
static long hfind(uint64_t key, int insert, int rep, int *isnew) {
  uint64_t h = hmix(key) & (HSIZE-1);
  while (htab[h]) { if (htab[h] == key) { if (isnew) *isnew = 0; return h; } h = (h+1) & (HSIZE-1); }
  if (!insert) return -1;
  htab[h] = key; hrep[h] = rep; if (isnew) *isnew = 1; return h;
}

static int X[10];
static void dfs(int start, int k) {
  bs H; int cur[10];
  for (int i = 0; i < k; i++) cur[i] = X[i];
  closure(cur, k, -1, &H);
  for (int ci = start; ci < ncl; ci++) {
    int c = cl[ci];
    if (has(&H, c)) continue;
    int ok = 1, tmp[10];
    for (int i = 0; i < k && ok; i++) {
      int m = 0;
      for (int j = 0; j < k; j++) if (j != i) tmp[m++] = X[j];
      tmp[m++] = c;
      if (closure(tmp, m, X[i], NULL)) ok = 0;
    }
    if (!ok) continue;
    X[k] = c;
    if (closure(X, k+1, -1, NULL) == n) {
      cnt[k+1]++;
      if (hashmode) { if (hfind(key_of(X, k+1), 0, 0, NULL) >= 0) found[k+1]++; else notfound++; }
      else { int ni = 0; for (int i = 0; i <= k; i++) ni += isinv[X[i]]; cntinv[k+1][ni]++; }
    } else if (k + 1 < 9) dfs(ci + 1, k + 1);
  }
}

int main(int argc, char **argv) {
  FILE *fp = fopen(argv[1], "r"), *fa = fopen(argv[2], "r"), *fs = fopen(argv[3], "r");
  htab = calloc(HSIZE, sizeof(uint64_t)); hrep = calloc(HSIZE, sizeof(int));
  // load all set reps
  static int sg[50000], sk[50000], sv[50000][8]; int ns = 0, curg = -1;
  char line[1<<16];
  while (fgets(line, sizeof line, fs)) {
    if (line[0] == 'G') sscanf(line+2, "%d", &curg);
    else if (line[0] == 'S') { char *p = line+2; int k = 0, v, off; while (sscanf(p, "%d%n", &v, &off) == 1) { sv[ns][k++] = v; p += off; } sg[ns] = curg; sk[ns] = k; ns++; }
  }
  int want[400], nw = 0; for (int i = 4; i < argc; i++) want[nw++] = atoi(argv[i]);
  int g, N, dg, ga; long long asz;
  int totalbad = 0;
  while (fscanf(fp, " G %d %d %d", &g, &N, &dg) == 3) {
    n = N; deg = dg;
    for (int i = 0; i < n; i++) for (int j = 0; j < deg; j++) if (fscanf(fp, "%d", &perm[i][j]) != 1) return 1;
    int sel = nw == 0, cmode = 0;
    for (int i = 0; i < nw; i++) { if (want[i] == g) sel = 1; if (want[i] == -g) sel = cmode = 1; }
    // advance aut file to this group
    if (fscanf(fa, " G %d %d %lld %d", &ga, &N, &asz, &na) != 4 || ga != g) { printf("aut file mismatch at %d\n", g); return 1; }
    for (int a = 0; a < na; a++) for (int i = 0; i < n; i++) if (fscanf(fa, "%d", &aut[a][i]) != 1) return 1;
    if (!sel) continue;
    // multiplication table: x*y = apply x then y
    for (int x = 0; x < n; x++) for (int y = 0; y < n; y++) {
      int c[MAXD]; for (int t = 0; t < deg; t++) c[t] = perm[y][perm[x][t]];
      int z; for (z = 0; z < n; z++) if (!memcmp(c, perm[z], deg*sizeof(int))) break;
      if (z == n) { printf("not closed\n"); return 1; }
      mul[x][y] = z;
    }
    for (int x = 0; x < n; x++) { if (mul[0][x] != x) { printf("id\n"); return 1; } for (int y = 0; y < n; y++) if (mul[x][y] == 0) inv_[x] = y; }
    // automorphism check
    for (int a = 0; a < na; a++) {
      int seen[MAXN] = {0};
      for (int i = 0; i < n; i++) seen[aut[a][i]]++;
      for (int i = 0; i < n; i++) if (seen[i] != 1) { printf("aut not bijective g%d\n", g); return 1; }
      for (int x = 0; x < n; x++) for (int y = 0; y < n; y++) if (aut[a][mul[x][y]] != mul[aut[a][x]][aut[a][y]]) { printf("aut not hom g%d\n", g); return 1; }
    }
    ncl = 0;
    for (int x = 0; x < n; x++) { crep[x] = x < inv_[x] ? x : inv_[x]; isinv[x] = (x != 0 && inv_[x] == x); }
    for (int x = 1; x < n; x++) if (crep[x] == x) cl[ncl++] = x;
    memset(cnt, 0, sizeof cnt); memset(found, 0, sizeof found); memset(cntinv, 0, sizeof cntinv); notfound = 0;
    hashmode = !cmode;
    long long orb[10] = {0}; int nreps = 0, dup = 0, invalid = 0;
    if (hashmode) memset(htab, 0, HSIZE*sizeof(uint64_t));
    static uint64_t *queue = NULL; if (!queue) queue = malloc(sizeof(uint64_t) * (HSIZE/2));
    for (int r = 0; r < ns; r++) if (sg[r] == g) {
      nreps++;
      int k = sk[r], *s = sv[r];
      // validate rep: class reps, irredundant, generating
      int ok = closure(s, k, -1, NULL) == n;
      for (int i = 0; i < k; i++) { if (crep[s[i]] != s[i] || s[i] == 0) ok = 0; int tmp[8], m = 0; for (int j = 0; j < k; j++) if (j != i) tmp[m++] = s[j]; if (closure(tmp, m, s[i], NULL)) ok = 0; }
      if (!ok) { invalid++; continue; }
      if (!hashmode) continue;
      int isnew; uint64_t key = key_of(s, k);
      hfind(key, 1, r, &isnew);
      if (!isnew) { dup++; continue; }
      long qh = 0, qt = 0; queue[qt++] = key; orb[k]++;
      while (qh < qt) {
        uint64_t kk = queue[qh++]; int el[8];
        for (int i = k-1; i >= 0; i--) { el[i] = (int)(kk & 255) - 1; kk >>= 8; }
        for (int a = 0; a < na; a++) {
          int im[8]; for (int i = 0; i < k; i++) im[i] = crep[aut[a][el[i]]];
          uint64_t k2 = key_of(im, k);
          hfind(k2, 1, r, &isnew);
          if (isnew) { queue[qt++] = k2; orb[k]++; }
        }
      }
    }
    X[0] = 0; dfs(0, 0);
    int bad = invalid || dup || notfound;
    for (int k = 1; k < 10; k++) if (hashmode && (orb[k] != cnt[k] || found[k] != cnt[k])) bad = 1;
    totalbad += bad;
    printf("G %d aut=%lld reps=%d invalid=%d dup=%d", g, asz, nreps, invalid, dup);
    for (int k = 1; k < 10; k++) if (cnt[k] || orb[k]) printf(" k%d:brute=%lld orbits=%lld", k, cnt[k], orb[k]);
    if (!hashmode) for (int k = 1; k < 10; k++) for (int j = 0; j < 10; j++) if (cntinv[k][j]) printf(" [k%d inv%d=%lld]", k, j, cntinv[k][j]);
    printf(" notfound=%lld %s\n", notfound, bad ? (hashmode ? "BAD" : "COUNTONLY") : "OK");
    fflush(stdout);
  }
  printf("done bad=%d\n", totalbad);
  return 0;
}
