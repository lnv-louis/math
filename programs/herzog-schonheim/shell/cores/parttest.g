# Random coset partitions (indices may repeat) of G = F x C, F simple; checks of Theorem S (single class)
# inequalities.  Distinct-index partitions do not occur at these orders, so only the inequalities are tested.
DensMult := function(X)  # density of the integers divisible by some x in X
  local L;
  X := Set(X); L := Lcm(X);
  return Sum(Filtered(DivisorsInt(L), d -> ForAny(X, x -> d mod x = 0)), d -> Phi(L / d)) / L;
end;
RandPart := function(G, F, hom, steps)
  local parts, i, j, x, H, K, T, Q, subs;
  parts := [[One(G), G]];
  Q := Image(hom);
  if Size(Q) > 1 and Random([1..3]) > 1 then
    subs := Filtered(AllSubgroups(Q), S -> Size(S) < Size(Q));
    K := PreImage(hom, Random(subs));
    parts := List(RightTransversal(G, K), t -> [t^-1, K]);
  fi;
  for i in [1..steps] do
    j := Random([1..Length(parts)]);
    x := parts[j][1]; H := parts[j][2];
    if Size(H) = 1 then continue; fi;
    K := Random(MaximalSubgroups(H));
    if Random([1..3]) = 1 and Size(K) > 1 then K := Random(MaximalSubgroups(K)); fi;
    T := RightTransversal(H, K);
    Remove(parts, j);
    Append(parts, List(T, t -> [x * t^-1, K]));
  od;
  return parts;
end;
PTest := function(name, F0, C, M, GPc, Pi, steps, trials)
  local G, F, hom, Q, r, t, parts, info, p, x, K, h, l, fib, bad, nu, T, IJ, dU, dK, dV, mx, q, a, b, nparts, nfib;
  G := DirectProduct(F0, C); F := Image(Embedding(G, 1));
  hom := NaturalHomomorphismByNormalSubgroup(G, F); Q := Image(hom); r := Size(Q);
  bad := 0; mx := 0; nparts := 0; nfib := 0;
  for t in [1..trials] do
    parts := RandPart(G, F, hom, steps);
    nparts := nparts + Length(parts);
    if Sum(parts, p -> Size(p[2])) <> Size(G) then Print("NOT A PARTITION\n"); bad := bad + 1; fi;
    info := [];
    for p in parts do
      x := p[1]; K := p[2];
      h := Index(G, ClosureGroup(K, F)); l := Index(F, Intersection(K, F));
      Add(info, rec(h := h, l := l, img := Set(List(Elements(Image(hom, K)), k -> Image(hom, x) * k))));
    od;
    # class membership (every local index > 1 is a multiple of some m in M)
    if ForAny(info, i -> i.l > 1 and not ForAny(M, m -> i.l mod m = 0)) then Print("CLASS FAIL\n"); bad := bad + 1; fi;
    for q in Elements(Q) do
      fib := Filtered(info, i -> q in i.img);
      if Sum(fib, i -> 1 / i.l) <> 1 then Print("FIBRE IDENTITY FAIL\n"); bad := bad + 1; fi;
      fib := Filtered(fib, i -> i.l > 1);
      nfib := nfib + 1;
      for a in fib do for b in fib do
        if Gcd(a.l, b.l) = 1 then Print("COPRIME FIBRE FAIL\n"); bad := bad + 1; fi;
      od; od;
    od;
    IJ := Filtered(info, i -> i.l > 1);
    if IJ = [] then continue; fi;
    nu := Sum(IJ, i -> 1 / (i.h * i.l));
    T := Union(List(IJ, i -> i.img));
    if Length(T) <> r * nu then Print("T FAIL\n"); bad := bad + 1; fi;
    dU := DensMult(List(IJ, i -> i.h));
    if dU > Length(T) / r then Print("SUN FAIL\n"); bad := bad + 1; fi;
    dK := DensMult(Concatenation(List(IJ, i -> List(M, m -> i.h * m))));
    if dK > GPc * dU then Print("GP FAIL ", dK, " ", GPc * dU, "\n"); bad := bad + 1; fi;
    dV := Sum(Set(List(IJ, i -> i.h * i.l)), d -> 1 / d);
    if dV > Pi * dK then Print("V-IN-K FAIL\n"); bad := bad + 1; fi;
    if Pi * dK > Pi * GPc * nu then Print("CHAIN FAIL\n"); bad := bad + 1; fi;
    if Pi * dK / nu > mx then mx := Pi * dK / nu; fi;
  od;
  Print(name, " |G|=", Size(G), " r=", r, " trials=", trials, " parts=", nparts, " fibres=", nfib,
        " fails=", bad, " max W(K)/nu=", mx, " (", Float(mx), ") bound Pi*GP=", Pi * GPc, "\n");
end;
Reset(GlobalMersenneTwister, 2744); Reset(GlobalRandomSource, 2744);
PTest("PSL(2,7)xC2", PSL(2,7), CyclicGroup(IsPermGroup, 2), [7,8], 1/4, 7/2, 6, 60);
PTest("PSL(2,7)xC3", PSL(2,7), CyclicGroup(IsPermGroup, 3), [7,8], 1/4, 7/2, 6, 60);
PTest("PSL(2,7)xC4", PSL(2,7), CyclicGroup(IsPermGroup, 4), [7,8], 1/4, 7/2, 6, 60);
PTest("PSL(2,7)xS3", PSL(2,7), SymmetricGroup(3), [7,8], 1/4, 7/2, 6, 60);
PTest("PSL(2,7)xC6", PSL(2,7), CyclicGroup(IsPermGroup, 6), [7,8], 1/4, 7/2, 6, 60);
PTest("PSL(2,8)xC2", PSL(2,8), CyclicGroup(IsPermGroup, 2), [9,28], 1/7, 7/2, 6, 60);
PTest("PSL(2,8)xC3", PSL(2,8), CyclicGroup(IsPermGroup, 3), [9,28], 1/7, 7/2, 6, 60);
PTest("PSL(2,11)xC2", PSL(2,11), CyclicGroup(IsPermGroup, 2), [11,12], 1/6, 33/8, 6, 60);
PTest("A7xC2", AlternatingGroup(7), CyclicGroup(IsPermGroup, 2), [7,15], 1/5, 35/8, 5, 40);
PTest("A8xC2", AlternatingGroup(8), CyclicGroup(IsPermGroup, 2), [8,15,28,35], 61/280, 35/8, 5, 30);
PTest("A8xC3", AlternatingGroup(8), CyclicGroup(IsPermGroup, 3), [8,15,28,35], 61/280, 35/8, 5, 30);
QUIT;
