# Level-chain construction for Theorem A (G' = V4 central).
# Cycles live in Q = G/N, N = <z>; labels are elements of G (S^{+-1}).
# Cycle record: rec(v := [Q elts], l := [G elts]) with v[i+1] = v[i]*hom(l[i]) (cyclic).

CycNeg := function(C)
  local L, v, l, i;
  L := Length(C.v);
  v := Reversed(C.v);
  # reversed vertex list v_L, v_{L-1}, ..., v_1 ; edge v_{i+1} -> v_i has label l_i^-1
  l := [];
  for i in [L-1, L-2 .. 1] do Add(l, C.l[i]^-1); od;
  Add(l, C.l[L]^-1);
  return rec(v := v, l := l);
end;

CycTrans := function(y, C)
  return rec(v := List(C.v, x -> y*x), l := ShallowCopy(C.l));
end;

# rotate so that the cycle starts at index k
CycRot := function(C, k)
  local L;
  L := Length(C.v);
  return rec(v := Concatenation(C.v{[k..L]}, C.v{[1..k-1]}),
             l := Concatenation(C.l{[k..L]}, C.l{[1..k-1]}));
end;

FindEdge := function(C, g, h)  # oriented edge g -> h, return index i with v[i]=g, v[i+1]=h
  local L, i;
  L := Length(C.v);
  for i in [1..L] do
    if C.v[i] = g and C.v[(i mod L)+1] = h then return i; fi;
  od;
  return fail;
end;

# connected sum X #_tau^sigma Y : X contains [g](tau), Y contains [g sig tau](tau^-1)
ConnSum := function(X, Y, g, tau, sig, hom)
  local i, k, Xr, Yr, LX, LY, gt, gs, gst;
  gt := g*Image(hom, tau); gs := g*Image(hom, sig); gst := gs*Image(hom, tau);
  i := FindEdge(X, g, gt); k := FindEdge(Y, gst, gs);
  if i = fail or k = fail then Error("ConnSum: edge missing"); fi;
  if gst*Image(hom, sig)^-1 <> gt then Error("ConnSum: square does not close"); fi;
  LX := Length(X.v); LY := Length(Y.v);
  Xr := CycRot(X, (i mod LX)+1);   # starts at gt, ends at g, last label is removed edge
  Yr := CycRot(Y, (k mod LY)+1);   # starts at gs, ends at gst
  return rec(v := Concatenation(Xr.v, Yr.v),
             l := Concatenation(Xr.l{[1..LX-1]}, [sig], Yr.l{[1..LY-1]}, [sig^-1]));
end;

Volt := function(C) return Product(C.l); end;

IsHamQ := function(C, Qsize, hom)
  local L, i;
  L := Length(C.v);
  if L <> Qsize or Size(Set(C.v)) <> L then return false; fi;
  for i in [1..L] do
    if C.v[i]*Image(hom, C.l[i]) <> C.v[(i mod L)+1] then return false; fi;
  od;
  return true;
end;

IsHamLift := function(C, G)  # FGL check: word repeated |N| times is Hamiltonian in G
  local w, x, seen, s;
  w := Concatenation(C.l, C.l);
  x := One(G); seen := [x];
  for s in w do x := x*s; Add(seen, x); od;
  return x = One(G) and Size(Set(seen{[1..Length(w)]})) = Size(G);
end;

# comb in M = <a,b>G'/G', lifted twice to Q
CombCycle := function(G, a, b, hom, Dp)
  local Gb, hb, n, m, w, i, C, x, j;
  hb := NaturalHomomorphismByNormalSubgroup(G, Dp);
  n := Order(Image(hb, a));
  m := Size(Subgroup(Image(hb), [Image(hb,a), Image(hb,b)])) / n;
  if n mod 2 <> 0 or m < 2 then Error("comb: n odd or m<2"); fi;
  w := ShallowCopy(ListWithIdenticalEntries(m-1, b));
  for i in [1..(n-2)/2] do
    Append(w, [a]); Append(w, ListWithIdenticalEntries(m-2, b^-1));
    Append(w, [a]); Append(w, ListWithIdenticalEntries(m-2, b));
  od;
  Append(w, [a]); Append(w, ListWithIdenticalEntries(m-1, b^-1));
  Append(w, ListWithIdenticalEntries(n-1, a^-1));
  w := Concatenation(w, w);
  x := One(Image(hom)); C := rec(v := [], l := w);
  for j in [1..Length(w)] do Add(C.v, x); x := x*Image(hom, w[j]); od;
  if x <> One(Image(hom)) then Error("comb not closed"); fi;
  return C;
end;

# extend base cycle C (on subgroup H of Q) by sig, m translates, using base edge index seq p[1..m-1]
ChainExtend := function(C, sig, m, pseq, hom)
  local X, y, eps, i, p, L, g, tau, lam, yp, Y, Cn;
  Cn := CycNeg(C);
  L := Length(C.v);
  X := C; y := One(Image(hom)); eps := 1;
  for i in [1..m-1] do
    p := pseq[i]; lam := C.l[p];
    if eps = 1 then
      g := y*C.v[p]; tau := lam;
      yp := g*Image(hom, sig)*C.v[p]^-1;
      Y := CycNeg(CycTrans(yp, C)); eps := -1;
    else
      g := y*C.v[(p mod L)+1]; tau := lam^-1;
      yp := g*Image(hom, sig)*Image(hom, lam)^-1*C.v[p]^-1;
      Y := CycTrans(yp, C); eps := 1;
    fi;
    X := ConnSum(X, Y, g, tau, sig, hom);
    y := yp;
  od;
  return X;
end;

# choose edge sequence: L steps, list of (index,type) good edges, desired parity par
EdgeSeq := function(good, L, par)
  local E1, E0, s, i;
  E1 := Filtered(good, e -> e[2] = 1); E0 := Filtered(good, e -> e[2] = 0);
  if L = 0 then if par = 0 then return []; else return fail; fi; fi;
  if Length(E1) >= 2 then
    s := List([1..L], i -> E1[2 - (i mod 2)][1]);  # e1,e2,e1,...
    if L mod 2 = par then return s; fi;
    if Length(E0) >= 1 then s[1] := E0[1][1]; return s; fi;
    return fail;
  elif Length(E0) >= 2 then
    s := List([1..L], i -> E0[2 - (i mod 2)][1]);
    if par = 0 then return s; fi;
    if Length(E1) >= 1 then s[1] := E1[1][1]; return s; fi;
    return fail;
  fi;
  return fail;
end;
