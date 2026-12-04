# full lattices (proper indices) of 20160#1..3, in the census log format
SizeScreen([8192,24]);
LOG := "lat_new.log"; PrintTo(LOG, "");
for i in [1..3] do
  m := 20160;
  F := Image(SmallerDegreePermutationRepresentation(PerfectGroup(IsPermGroup, m, i)));
  t := Runtime();
  cc := ConjugacyClassesSubgroups(F);
  idx := Filtered(Set(List(cc, c -> m / Size(Representative(c)))), d -> d > 1);
  AppendTo(LOG, "L ", m, " ", i, " perfect=", IsPerfectGroup(F), " size=", Size(F), " deg=", NrMovedPoints(F), " ncls=", Length(cc),
           " ms=", Runtime()-t, " idx=", idx, "\n");
od;
AppendTo(LOG, "DONE\n");
QUIT;
