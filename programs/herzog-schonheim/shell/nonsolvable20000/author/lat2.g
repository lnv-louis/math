# lat2.g: Lambda(G) by full lattice for the actual groups G of the open pairs.
#  (1) G = F x C_p for the pairs with r = p prime.
#  (2) every G of order 13440 with G^(oo) = 960#i: G = C7 x Q or C7 : Q (inversion via Q/Q'),
#      Q = F x C2 or Q = preimage in Aut(F) of an order-2 subgroup of Out(F).
# One line per group: "LAM <name> <order> <perfect residual size> <comma-separated indices>".
LOG := "lat2.log";
PrintTo(LOG, "# lat2.g output\n");
Lam := function(G)
  local l;
  l := Set(List(ConjugacyClassesSubgroups(G), c -> Index(G, Representative(c))));
  return Filtered(l, x -> x > 1);
end;
Out1 := function(name, G)
  local l, t;
  t := Runtime();
  l := Lam(G);
  AppendTo(LOG, "LAM ", name, " ", Size(G), " ", Size(PerfectResiduum(G)), " ",
    JoinStringsWithSeparator(List(l, String), ","), "\n");
  AppendTo(LOG, "# ms ", Runtime() - t, "\n");
end;
pairs := [[960,1,[7,11,13,17,19]],[960,2,[7,11,13,17,19]],[1920,1,[7]],[1920,2,[7]],[1920,3,[7]],
          [1920,5,[7]],[1920,6,[7]],[1920,7,[7]],[2160,1,[7]]];
for pr in pairs do
  FF := Image(IsomorphismPermGroup(PerfectGroup(pr[1], pr[2])));
  for p in pr[3] do
    G := DirectProduct(FF, CyclicGroup(IsPermGroup, p));
    Out1(Concatenation(String(pr[1]), "#", String(pr[2]), "xC", String(p)), G);
  od;
od;
# (2) order 13440
for k in [1, 2] do
  FF := Image(IsomorphismPermGroup(PerfectGroup(960, k)));
  A := AutomorphismGroup(FF);
  iso := IsomorphismPermGroup(A);
  AP := Image(iso);
  inn := Image(iso, InnerAutomorphismsAutomorphismGroup(A));
  hom := NaturalHomomorphismByNormalSubgroup(AP, inn);
  out := Image(hom);
  Qs := [DirectProduct(FF, CyclicGroup(IsPermGroup, 2))];
  for c in ConjugacyClassesSubgroups(out) do
    if Size(Representative(c)) = 2 then
      Add(Qs, PreImage(hom, Representative(c)));
    fi;
  od;
  AppendTo(LOG, "# 960#", k, ": |Out| = ", Size(out), ", number of Q = ", Length(Qs), "\n");
  C7 := CyclicGroup(IsPermGroup, 7);
  g7 := GeneratorsOfGroup(C7)[1];
  inv := GroupHomomorphismByImages(C7, C7, [g7], [g7^-1]);
  AC := Group(inv);
  for j in [1 .. Length(Qs)] do
    Q := Qs[j];
    D := DerivedSubgroup(Q);
    AppendTo(LOG, "# Q", j, ": order ", Size(Q), ", |Q'| = ", Size(D), ", IdPerfect(Q') = ",
      PerfectIdentification(D), "\n");
    Out1(Concatenation("960#", String(k), "_Q", String(j), "xC7"), DirectProduct(Q, C7));
    gens := GeneratorsOfGroup(Q);
    phi := GroupHomomorphismByImages(Q, AC, gens,
             List(gens, function(g) if g in D then return One(AC); else return inv; fi; end));
    Out1(Concatenation("960#", String(k), "_Q", String(j), "sdC7"), SemidirectProduct(Q, phi, C7));
  od;
od;
QUIT;
