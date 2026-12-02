# like lat_body.g, but works in a smaller-degree faithful permutation representation
SizeScreen([8192,24]);
for pr in ORDS do
  m := pr[1]; i := pr[2];
  F0 := PerfectGroup(IsPermGroup, m, i);
  F := Image(SmallerDegreePermutationRepresentation(F0));
  t := Runtime();
  cc := ConjugacyClassesSubgroups(F);
  idx := Filtered(Set(List(cc, c -> m / Size(Representative(c)))), d -> d > 1);
  AppendTo(LOG, "L ", m, " ", i, " perfect=", IsPerfectGroup(F), " size=", Size(F), " deg=", NrMovedPoints(F), " ncls=", Length(cc),
           " ms=", Runtime()-t, " idx=", idx, "\n");
od;
AppendTo(LOG, "DONE\n");
QUIT;
