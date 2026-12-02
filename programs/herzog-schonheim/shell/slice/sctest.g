# Falsification test of the Slice Lemma (proofs3.md, Lemma SL) on random coset partitions
# (repeated indices allowed; the lemma does not use distinctness).
# For each nonempty set pi of primes of r = |G/F|, every Hall pi'-subgroup K of Q (all conjugates)
# and every left coset xK: sum over pi-local parts i of |X_i cap xK|/l_i = |K| * Lambda_pi,
# Lambda_pi = sum over pi-local parts of 1/d_i; and Lambda_pi >= 1/(l_i * (h_i)_{pi'}) for each pi-local i.
SetInfoLevel(InfoWarning, 0);
Reset(GlobalMersenneTwister, 2741);; Reset(GlobalRandomSource, 2741);;
Resid := function(G) local F; F := G; while not IsPerfectGroup(F) do F := DerivedSubgroup(F); od; return F; end;
PPart := function(n, pi) return Product(Filtered(Factors(n), p -> p in pi), 1); end;

RunSL := function(name, G, ntrials, maxparts)
  local F, phi, Q, r, ccs, types, Y, l, parts, steps, s, i, g, H, K, new, info, x, tot, fails, pis, pi, pic,
        Ks, loc, Lam, cos, mass, xK, nchk, tstart, minslack, sl;
  tstart := Runtime();
  F := Resid(G); phi := NaturalHomomorphismByNormalSubgroup(G, F); Q := Image(phi); r := Size(Q);
  ccs := List(ConjugacyClassesSubgroups(G), Representative);
  types := [Filtered(ccs, Y -> IsSubset(Y, F)), Filtered(ccs, Y -> not IsSubset(Y, F))];
  pis := Filtered(Combinations(Set(Factors(r))), c -> c <> []);
  Print(name, " |G|=", Size(G), " r=", r, " Q=", StructureDescription(Q), " F=", IdGroup(F), "\n");
  tot := 0; fails := 0; nchk := 0; minslack := infinity;
  while tot < ntrials do
    parts := [[One(G), G]];
    steps := Random([2..8]);
    for s in [1..steps] do
      i := Random([1..Length(parts)]);
      g := parts[i][1]; H := parts[i][2];
      Y := Random(Random(types)) ^ Random(G);
      K := Intersection(H, Y);
      if Size(K) = Size(H) or Index(H, K) > 120 or Length(parts) - 1 + Index(H, K) > maxparts then continue; fi;
      new := List(RightTransversal(H, K), t -> [g * t^-1, K]);
      parts := Concatenation(parts{[1..i-1]}, new, parts{[i+1..Length(parts)]});
    od;
    if Length(parts) < 2 then continue; fi;
    tot := tot + 1;
    info := List(parts, x -> rec(d := Index(G, x[2]), h := Index(G, ClosureGroup(x[2], F)),
                  l := Index(F, Intersection(x[2], F)),
                  X := Set(List(AsList(Image(phi, x[2])), q -> Image(phi, x[1]) * q))));
    if Sum(info, x -> 1/x.d) <> 1 then fails := fails + 1; Print("not a partition\n"); fi;
    for pi in pis do
      pic := Filtered(Set(Factors(r)), p -> not p in pi);
      loc := Filtered(info, x -> PPart(x.h, pi) > 1);
      Lam := Sum(loc, x -> 1/x.d, 0);
      Ks := ConjugateSubgroups(Q, HallSubgroup(Q, pic));
      for K in Ks do
        for cos in RightCosets(Q, K) do   # right cosets of K^-1-images = left cosets: use x*K below
          xK := Set(List(AsList(K), k -> Representative(cos)^-1 * k));  # left coset x^-1 K
          mass := Sum(loc, x -> Size(Intersection(x.X, xK)) / x.l, 0);
          nchk := nchk + 1;
          if mass <> Size(K) * Lam then fails := fails + 1; Print("FAIL uniform ", name, " pi=", pi, "\n"); fi;
        od;
      od;
      for x in loc do
        sl := Lam - 1 / (x.l * (x.h / PPart(x.h, pi)));
        nchk := nchk + 1;
        if sl < 0 then fails := fails + 1; Print("FAIL SC ", name, " pi=", pi, " part ", [x.l, x.h], "\n"); fi;
        if sl < minslack then minslack := sl; fi;
      od;
    od;
  od;
  Print("  partitions ", tot, " checks ", nchk, " failures ", fails, " min SC slack ", minslack,
        " time ", Int((Runtime() - tstart) / 1000), "s\n");
end;
P := G -> Image(IsomorphismPermGroup(G));;
A5 := AlternatingGroup(5);;
RunSL("A5xS3", P(DirectProduct(A5, SymmetricGroup(3))), 150, 120);
RunSL("A5xA4", P(DirectProduct(A5, AlternatingGroup(4))), 120, 120);
RunSL("A5x(C7:C3)", P(DirectProduct(A5, SmallGroup(21, 1))), 120, 120);
RunSL("A5xC14", P(DirectProduct(A5, CyclicGroup(14))), 120, 120);
RunSL("S5xS3", P(DirectProduct(SymmetricGroup(5), SymmetricGroup(3))), 120, 120);
RunSL("A5xS4", P(DirectProduct(A5, SymmetricGroup(4))), 80, 120);
ns := First([1..NrSmallGroups(240)], function(k) local G, D;
  G := SmallGroup(240, k); D := DerivedSubgroup(G);
  return Size(D) = 120 and IdGroup(D) = [120, 5] and ComplementClassesRepresentatives(G, D) = []; end);;
RunSL("2.S5(nonsplit)xC3", P(DirectProduct(SmallGroup(240, ns), CyclicGroup(3))), 100, 120);
RunSL("2.S5(nonsplit)xC7", P(DirectProduct(SmallGroup(240, ns), CyclicGroup(7))), 60, 120);
QUIT;
