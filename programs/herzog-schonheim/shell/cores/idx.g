# Simple groups of order <= 20160 (GAP library), with all proper subgroup indices and maximal-subgroup indices.
L := AllSmallNonabelianSimpleGroups([1..20160]);
Print("COUNT ", Length(L), "\n");
for F in L do
  n := Size(F);
  cc := ConjugacyClassesSubgroups(F);
  idx := Set(List(cc, c -> n / Size(Representative(c))));
  idx := Filtered(idx, d -> d > 1);
  mx := Set(List(MaximalSubgroupClassReps(F), H -> n / Size(H)));
  Print("F ", n, " \"", StructureDescription(F), "\" idx=", idx, " max=", mx, "\n");
od;
QUIT;
