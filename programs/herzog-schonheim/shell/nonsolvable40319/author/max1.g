SizeScreen([8192,24]);
# maximal-subgroup indices, centre, for every perfect group of order 20001..40000
LOG := "max1.log";
PrintTo(LOG, "");
for m in [20001..40000] do
  for i in [1..NumberPerfectGroups(m)] do
    F := PerfectGroup(IsPermGroup, m, i);
    t := Runtime();
    mx := List(ConjugacyClassesMaximalSubgroups(F), c -> m / Size(Representative(c)));
    AppendTo(LOG, "P ", m, " ", i, " perfect=", IsPerfectGroup(F), " size=", Size(F), " deg=", NrMovedPoints(F),
          " zsize=", Size(Centre(F)), " maxidx=", Set(mx), " ms=", Runtime()-t, "\n");
  od;
od;
AppendTo(LOG, "DONE\n");
QUIT;
