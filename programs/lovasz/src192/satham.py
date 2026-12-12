# Exact Hamilton cycle search in Cay(G, S u S^-1) via SAT (successor vars + lazy subtour cuts).
# usage: python3 -B satham.py gid s1 s2 ... [--solver cadical|kissat]
import sys, json, subprocess, time, os
args = sys.argv[1:]; solver = 'cadical'
if '--solver' in args:
    i = args.index('--solver'); solver = args[i+1]; del args[i:i+2]
g = args[0]; S = list(map(int, args[1:]))
mul = json.load(open('tables.json'))[g]; n = len(mul)
inv = [row.index(0) for row in mul]
D = sorted(set(S) | {inv[s] for s in S})
arcs = {}; nv = 0
for v in range(n):
    for s in D:
        w = mul[v][s]
        if (v, w) not in arcs: nv += 1; arcs[(v, w)] = nv
outs = {v: [] for v in range(n)}; ins = {v: [] for v in range(n)}
for (v, w), x in arcs.items(): outs[v].append(x); ins[w].append(x)
base = []
for v in range(n):
    for L in (outs[v], ins[v]):
        base.append(list(L))
        for a in range(len(L)):
            for b in range(a+1, len(L)): base.append([-L[a], -L[b]])
for (v, w), x in arcs.items():
    if (w, v) in arcs and v < w: base.append([-x, -arcs[(w, v)]])
cuts = []
tmp = 'cnf_%s_%s.cnf' % (g, '_'.join(map(str, S)))
t0 = time.time(); it = 0
while True:
    it += 1
    cl = base + cuts
    with open(tmp, 'w') as f:
        f.write('p cnf %d %d\n' % (nv, len(cl)))
        for c in cl: f.write(' '.join(map(str, c)) + ' 0\n')
    r = subprocess.run([solver, '-q', tmp] if solver == 'cadical' else [solver, '-q', tmp], capture_output=True, text=True)
    lines = r.stdout.split('\n')
    st = [l for l in lines if l.startswith('s ')]
    if not st or 'UNSAT' in st[0]:
        print('RESULT', g, S, 'UNSAT' if st else 'ERR', 'iters', it, 'cuts', len(cuts), 'time %.1f' % (time.time()-t0)); break
    val = set()
    for l in lines:
        if l.startswith('v '):
            for t in l[2:].split():
                t = int(t)
                if t > 0: val.add(t)
    succ = {}
    for (v, w), x in arcs.items():
        if x in val: succ[v] = w
    seen = set(); comps = []
    for v in range(n):
        if v in seen: continue
        c = []; u = v
        while u not in seen: seen.add(u); c.append(u); u = succ[u]
        comps.append(c)
    if len(comps) == 1:
        # build word of generator letters from identity
        cyc = []; u = 0
        for _ in range(n): cyc.append(u); u = succ[u]
        word = []
        for k in range(n):
            a, b = cyc[k], cyc[(k+1) % n]
            s = [t for t in D if mul[a][t] == b]; word.append(s[0])
        print('RESULT', g, S, 'SAT', 'iters', it, 'cuts', len(cuts), 'time %.1f' % (time.time()-t0))
        print('WORD', ' '.join(map(str, word)))
        break
    for c in comps:
        C = set(c)
        cuts.append([x for (v, w), x in arcs.items() if v in C and w not in C])
    if it % 20 == 0: print('iter', it, 'comps', len(comps), 'cuts', len(cuts), 'time %.1f' % (time.time()-t0), flush=True)
os.remove(tmp)
