import itertools, random, sys
sys.path.insert(0, __import__('os').path.dirname(__file__))
from planexist import span, make_beta
def comps(S, beta, z):
    n=len(S); p=list(range(n))
    def f(x):
        while p[x]!=x: x=p[x]
        return x
    for i,j in itertools.combinations(range(n),2):
        if beta(S[i],S[j])==z: p[f(i)]=f(j)
    return len({f(i) for i in range(n)})
random.seed(5); hist={}
for trial in range(300000):
    d = random.choice((3,4,5,6))
    pairs=[(i,j) for i in range(d) for j in range(i+1,d)]
    vals={p:random.randrange(4) for p in pairs}; beta=make_beta(d,vals)
    k=random.randint(4,8)
    if k>=2**d: continue
    S=random.sample(range(1,2**d),k)
    if any(beta(x,y)==0 for x,y in itertools.combinations(S,2)): continue
    if span(S)!=set(range(2**d)): continue
    if any(span([t for t in S if t!=s])!=set(range(2**d)) for s in S): continue
    if span([beta(x,y) for x in S for y in S])!={0,1,2,3}: continue
    m=min(comps(S,beta,z) for z in (1,2,3))
    key=(d,len(S),m); hist[key]=hist.get(key,0)+1
for k in sorted(hist): print(k,hist[k])
