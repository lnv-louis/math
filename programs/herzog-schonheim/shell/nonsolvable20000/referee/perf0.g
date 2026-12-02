SizeScreen([8192,24]);
# completeness of the perfect-groups library up to 20160, and list of perfect groups of order <= 20000
LOG := "perf0.log";
PrintTo(LOG, "");
bad := Filtered([1..20160], m -> NumberPerfectGroups(m) = fail);
AppendTo(LOG, "FAILORDERS ", bad, "\n");
tot := 0;
for m in [2..20000] do
  k := NumberPerfectGroups(m);
  if k > 0 then
    for i in [1..k] do
      tot := tot + 1;
      F := PerfectGroup(IsPermGroup, m, i);
      t := Runtime();
      mx := List(ConjugacyClassesMaximalSubgroups(F), c -> m / Size(Representative(c)));
      AppendTo(LOG, "P ", m, " ", i, " perfect=", IsPerfectGroup(F), " size=", Size(F), " deg=", NrMovedPoints(F),
            " maxidx=", Set(mx), " ms=", Runtime()-t, "\n");
    od;
  fi;
od;
AppendTo(LOG, "TOTAL ", tot, "\n");
AppendTo(LOG, "DONE\n");
QUIT;
