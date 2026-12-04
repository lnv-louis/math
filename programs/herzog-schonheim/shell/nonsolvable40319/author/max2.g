SizeScreen([8192,24]);
# maximal-subgroup indices and centre for every perfect group of order 40001..60000 (appended format of max1.log)
LOG := "max2.log";
PrintTo(LOG, "");
for m in [40001..60000] do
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
