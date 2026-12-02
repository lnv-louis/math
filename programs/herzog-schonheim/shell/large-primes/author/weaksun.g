# Adversarial test of the weak Sun bound (Lemma K): |union| >= (7/8)*|L|*dens(U [L:L_j]Z)
# for random coset families in groups L with a normal A5 (or SL(2,5)) and solvable quotient.
# Families are forced to overlap: every coset passes through 1 or through a point of a small subgroup.
Reset(GlobalMersenneTwister, 2745);
DensMult := function(X)
  local L;
  X := Set(X); L := Lcm(X);
  return Sum(Filtered(DivisorsInt(L), d -> ForAny(X, x -> d mod x = 0)), d -> Phi(L / d)) / L;
end;
WS := function(name, L, trials)
  local subs, n, t, k, fam, K, x, U, r, mn, bad, pts, lows;
  subs := Filtered(Flat(List(ConjugacyClassesSubgroups(L), c -> AsList(c))), S -> Size(S) < Size(L));
  n := Size(L); mn := 2; bad := 0; lows := 0;
  pts := Elements(Random(Filtered(subs, S -> Size(S) in [2..6])));
  for t in [1..trials] do
    k := Random([2..4]); fam := [];
    U := [];
    while Length(fam) < k do
      K := Random(subs);
      if Index(L, K) > 120 then continue; fi;
      x := Random(pts);
      Add(fam, Index(L, K));
      U := Union(U, List(Elements(K), y -> x * y));
    od;
    r := Length(U) / (n * DensMult(fam));
    if r < mn then mn := r; fi;
    if r < 1 then lows := lows + 1; fi;
    if r < 7/8 then bad := bad + 1; Print("WEAK SUN FAIL ", fam, "\n"); fi;
  od;
  Print(name, " |L|=", n, " families=", trials, " ratio<1: ", lows, " fails(<7/8)=", bad,
        " min ratio=", mn, "\n");
end;
WS("A5xC2", DirectProduct(AlternatingGroup(5), CyclicGroup(IsPermGroup, 2)), 30000);
WS("A5xS3", DirectProduct(AlternatingGroup(5), SymmetricGroup(3)), 30000);
WS("S5xC2", DirectProduct(SymmetricGroup(5), CyclicGroup(IsPermGroup, 2)), 30000);
WS("SL(2,5)xC3", DirectProduct(Image(IsomorphismPermGroup(SL(2,5))), CyclicGroup(IsPermGroup, 3)), 30000);
WS("A5xC7", DirectProduct(AlternatingGroup(5), CyclicGroup(IsPermGroup, 7)), 30000);
QUIT;
