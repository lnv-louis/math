# Round 2. Exact test for the binding fibre type of the Pi_C = 5/4 LP:
#   x = |T∩y| = 29, an A-deficit and a B-deficit in y, and s_U(y) = 31/60.
# s_U = 31/60 at x = 29 forces A5 \ (T∩y) = disjoint union of one coset of each index
# 6, 10, 12, 15, 20, 30, 60 (fibre29.log: the only pairwise non-coprime index set with size sum 31).
# A- and B-deficits force T∩y to contain two disjoint minimal realizations a, b of bad triples.
# Search: fix the index-6 coset (A5 x A5 acts transitively on these 36 cosets by x -> g x h^-1),
# enumerate the index-10, 12, 15 cosets up to the stabiliser (order 100), then decide whether the
# 35-point rest contains disjoint a, b and, outside a ∪ b, disjoint cosets of index 20, 30, 60.
import itertools, time
import fincrit as fc
import fibretypes as ft

t0 = time.time()
G, L, pc = ft.G, ft.L, ft.pc
ix = {g: i for i, g in enumerate(G)}
inv = lambda p: tuple(sorted(range(len(p)), key=lambda i: p[i]))
def act(g, h):   # permutation of indices: x -> g x h^-1
    hi = inv(h)
    return [ix[fc.mul(fc.mul(g, x), hi)] for x in G]
def img(perm, m):
    out = 0
    while m:
        b = m & -m; i = b.bit_length() - 1; out |= 1 << perm[i]; m ^= b
    return out
# sanity: the action permutes left cosets of each index
P_all = [act(g, h) for g in G for h in G]
for l in (6, 10, 12, 15):
    S = set(L[l])
    assert all(img(p, m) in S for p in P_all[:200] for m in L[l][:10])
D = L[6][0]
stab = [p for p in P_all if img(p, D) == D]
print("stabiliser of the index-6 coset:", len(stab), f"({time.time()-t0:.0f}s)")
assert len(stab) == 100

BADR = set()
for S, sz in ft.BAD.items(): BADR |= ft.realizations(S, sz)
BADR = sorted(BADR)
full = (1 << 60) - 1

seen = set(); reps = []
c10 = [m for m in L[10] if not m & D]
for s in c10:
    for c in L[12]:
        if c & (D | s): continue
        for v in L[15]:
            if v & (D | s | c): continue
            key = min(tuple(sorted((img(p, s), img(p, c), img(p, v)))) for p in stab)
            if key in seen: continue
            seen.add(key); reps.append((s, c, v))
print("orbit representatives of (index-6, 10, 12, 15) partial tilings:", len(reps), f"({time.time()-t0:.0f}s)")

def fill_rest(rest):   # disjoint C3-coset, C2-coset, point inside rest
    for t in L[20]:
        if t & ~rest: continue
        r2 = rest & ~t
        for u in L[30]:
            if u & ~r2: continue
            if r2 & ~u: return True
    return False

hits = 0; pairs_tested = 0
for s, c, v in reps:
    Cm = full & ~(D | s | c | v)
    inside = [b for b in BADR if not b & ~Cm]
    found = False
    for a, b in itertools.combinations(inside, 2):
        if a & b or pc(a) + pc(b) > 29: continue
        pairs_tested += 1
        if fill_rest(Cm & ~(a | b)): found = True; break
    if found: hits += 1
print(f"representatives admitting the type: {hits} of {len(reps)} (disjoint pairs tested {pairs_tested}) "
      f"({time.time()-t0:.0f}s)")
print("RESULT x=29 A+B type with s_U = 31/60:", "POSSIBLE" if hits else "IMPOSSIBLE")
