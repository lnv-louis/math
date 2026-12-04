# full lattice of 21600#1 (census log format), to explain the T6/SPLIT label difference
SizeScreen([8192,24]);
LOG := "lat_new2.log"; PrintTo(LOG, "");
m := 21600;
F := Image(SmallerDegreePermutationRepresentation(PerfectGroup(IsPermGroup, m, 1)));
t := Runtime();
cc := ConjugacyClassesSubgroups(F);
idx := Filtered(Set(List(cc, c -> m / Size(Representative(c)))), d -> d > 1);
AppendTo(LOG, "L ", m, " 1 perfect=", IsPerfectGroup(F), " size=", Size(F), " deg=", NrMovedPoints(F), " ncls=", Length(cc),
         " ms=", Runtime()-t, " idx=", idx, "\n");
AppendTo(LOG, "DONE\n");
QUIT;
