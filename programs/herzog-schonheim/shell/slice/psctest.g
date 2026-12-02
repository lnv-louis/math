# Falsification test of Lemma PSC: if P = Sylow-p of Q = G/F has order p and is normal, the coverage
# of Q by the p-local parts (sum of 1/l_i over parts with p | h_i containing y) is constant on P-cosets,
# and a p-local part never meets a P-coset twice. Random coset partitions, repeated indices allowed.
SetInfoLevel(InfoWarning, 0);
Reset(GlobalMersenneTwister, 7274);; Reset(GlobalRandomSource, 7274);;
Resid := function(G) local F; F := G; while not IsPerfectGroup(F) do F := DerivedSubgroup(F); od; return F; end;
RunP := function(name, G, p, ntrials, maxparts)
  local F, phi, Q, P, ccs, types, parts, steps, s, i, g, H, Y, K, new, info, loc, cov, C, tot, fails, nchk;
  F := Resid(G); phi := NaturalHomomorphismByNormalSubgroup(G, F); Q := Image(phi);
  P := SylowSubgroup(Q, p);
  if Size(P) <> p or not IsNormal(Q, P) then Error("Sylow not normal of order p"); fi;
  ccs := List(ConjugacyClassesSubgroups(G), Representative);
  types := [Filtered(ccs, Y -> IsSubset(Y, F)), Filtered(ccs, Y -> not IsSubset(Y, F))];
  tot := 0; fails := 0; nchk := 0;
  while tot < ntrials do
    parts := [[One(G), G]]; steps := Random([2..8]);
    for s in [1..steps] do
      i := Random([1..Length(parts)]); g := parts[i][1]; H := parts[i][2];
      Y := Random(Random(types)) ^ Random(G); K := Intersection(H, Y);
      if Size(K) = Size(H) or Index(H, K) > 120 or Length(parts) - 1 + Index(H, K) > maxparts then continue; fi;
      new := List(RightTransversal(H, K), t -> [g * t^-1, K]);
      parts := Concatenation(parts{[1..i-1]}, new, parts{[i+1..Length(parts)]});
    od;
    if Length(parts) < 2 then continue; fi;
    tot := tot + 1;
    info := List(parts, x -> rec(h := Index(G, ClosureGroup(x[2], F)), l := Index(F, Intersection(x[2], F)),
                  X := Set(List(AsList(Image(phi, x[2])), q -> Image(phi, x[1]) * q))));
    loc := Filtered(info, x -> x.h mod p = 0);
    cov := y -> Sum(Filtered(loc, x -> y in x.X), x -> 1 / x.l, 0);
    for C in RightCosets(Q, P) do
      nchk := nchk + 1;
      if Length(Set(List(AsList(C), cov))) > 1 then fails := fails + 1; Print("FAIL const ", name, "\n"); fi;
      if ForAny(loc, x -> Size(Intersection(x.X, AsList(C))) > 1) then fails := fails + 1; Print("FAIL twice\n"); fi;
    od;
  od;
  Print(name, " r=", Size(Q), " Q=", StructureDescription(Q), " partitions ", tot, " coset checks ", nchk, " failures ", fails, "\n");
end;
Pm := G -> Image(IsomorphismPermGroup(G));;
A5 := AlternatingGroup(5);;
RunP("A5xC14", Pm(DirectProduct(A5, CyclicGroup(14))), 7, 120, 120);
RunP("A5x(C7:C3)", Pm(DirectProduct(A5, SmallGroup(21, 1))), 7, 120, 120);
RunP("A5x(C7:C6)", Pm(DirectProduct(A5, SmallGroup(42, 1))), 7, 80, 120);
RunP("A5xS3 (p=3)", Pm(DirectProduct(A5, SymmetricGroup(3))), 3, 150, 120);
ns := First([1..NrSmallGroups(240)], function(k) local G, D;
  G := SmallGroup(240, k); D := DerivedSubgroup(G);
  return Size(D) = 120 and IdGroup(D) = [120, 5] and ComplementClassesRepresentatives(G, D) = []; end);;
RunP("2.S5(nonsplit)xC7", Pm(DirectProduct(SmallGroup(240, ns), CyclicGroup(7))), 7, 60, 120);
QUIT;
