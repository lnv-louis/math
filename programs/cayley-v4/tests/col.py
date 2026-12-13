import itertools, random
def comps(n, edges):
    p=list(range(n))
    def f(x):
        while p[x]!=x: p[x]=p[p[x]]; x=p[x]
        return x
    for a,b in edges: p[f(a)]=f(b)
    return len({f(x) for x in range(n)})
for n in range(3,8):
    pairs=list(itertools.combinations(range(n),2))
    worst=0; cnt=0
    it = itertools.product(range(3),repeat=len(pairs)) if n<=5 else (tuple(random.randrange(3) for _ in pairs) for _ in range(200000))
    for col in it:
        if len(set(col))<2: continue
        m=min(comps(n,[e for e,c in zip(pairs,col) if c==k]) for k in range(3))
        worst=max(worst,m)
    print(n,worst)
