# P4: execute the proof of Lemma 5.2 literally on tight (V, beta, S); assert Prop 5.1 conditions 1-3.
import itertools, random, sys
from planexist import span, make_beta
def dim(vs): return len(span(vs)).bit_length()-1
def comps(S, beta, z):
    n=len(S); p=list(range(n))
    def f(x):
        while p[x]!=x: x=p[x]
        return x
    for i,j in itertools.combinations(range(n),2):
        if beta(S[i],S[j])==z: p[f(i)]=f(j)
    out={}
    for i in range(n): out.setdefault(f(i),[]).append(i)
    return list(out.values())
def case_i(S, beta, z, d):
    C=comps(S,beta,z)
    if len(C)==1:
        for a,b in itertools.combinations(range(len(S)),2):
            if beta(S[a],S[b])!=z: return z,[a,b]
        return None
    for reps in itertools.product(*C):
        if dim([S[r] for r in reps])<d:
            sp=span([S[r] for r in reps]); U=sp
            # extend to hyperplane not needed: B = S ∩ span(reps) suffices (proper subspace)
            return z,[i for i in range(len(S)) if S[i] in U]
    return None
def lemma52(S, beta, d):
    z=1
    r=case_i(S,beta,z,d)
    if r: return r,'i'
    C=comps(S,beta,z); k=len(C)
    assert k in (d,d+1), ('k',k,d)
    if k==d+1:
        assert all(len(c)==1 for c in C)
        for z2 in (2,3):
            if len(comps(S,beta,z2))==1:
                r=case_i(S,beta,z2,d); assert r; return r,'d+1'
        raise AssertionError('no connected colour')
    raise AssertionError('k=d case reached: proof says impossible')
def check(S,beta,d,z,B):
    assert any(beta(S[a],S[b])!=z for a,b in itertools.combinations(B,2)), 'cond1'
    assert dim([S[i] for i in B])<d, 'cond2'
    R=set(B); grew=True
    while grew:
        grew=False
        for o in range(len(S)):
            if o not in R and any(beta(S[o],S[r])==z for r in R): R.add(o); grew=True
    assert len(R)==len(S), 'cond3'
def tight(S,beta,d):
    full=set(range(2**d))
    if span(S)!=full: return False
    if any(beta(x,y)==0 for x,y in itertools.combinations(S,2)): return False
    if any(span([t for t in S if t!=s])!=full for s in S): return False
    return span([beta(x,y) for x in S for y in S])=={0,1,2,3}
random.seed(11); cnt={}; 
for trial in range(60000):
    d=random.choice((3,4,5))
    pairs=[(i,j) for i in range(d) for j in range(i+1,d)]
    vals={p:random.randrange(4) for p in pairs}; beta=make_beta(d,vals)
    S=random.sample(range(1,2**d),random.randint(4,min(8,2**d-1)))
    if not tight(S,beta,d): continue
    (z,B),how=lemma52(S,beta,d); check(S,beta,d,z,B)
    cnt[(d,how)]=cnt.get((d,how),0)+1
print(cnt)
