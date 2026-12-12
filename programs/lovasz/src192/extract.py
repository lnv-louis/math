# extract mult tables (replay.py convention) for chosen groups from permsub192.txt
import sys, json
want = set(map(int, sys.argv[1:]))
P = {}; cur = None
for line in open('../permsub192.txt'):
    t = line.split()
    if t[0] == 'G':
        cur = int(t[1]) if int(t[1]) in want else None
        if cur is not None: P[cur] = []
    elif cur is not None:
        P[cur].append(tuple(map(int, t)))
out = {}
for g, perms in P.items():
    idx = {p: k for k, p in enumerate(perms)}; n = len(perms); deg = len(perms[0])
    assert perms[0] == tuple(range(deg))
    mul = [[idx[tuple(perms[b][perms[a][x]] for x in range(deg))] for b in range(n)] for a in range(n)]
    out[g] = mul
json.dump(out, open('tables.json', 'w'))
print(sorted(out))
