# referee: library completeness 20001..40320; perfect groups 20001..40319: max indices, |Z|, |Aut| skipped
SizeScreen([8192,24]);
LOG := "perf1.log";
PrintTo(LOG, "");
bad := Filtered([1..40320], m -> NumberPerfectGroups(m) = fail);
AppendTo(LOG, "FAILORDERS ", bad, "\n");
tot := 0;
for m in [20001..40319] do
  k := NumberPerfectGroups(m);
  if k > 0 then
    for i in [1..k] do
      tot := tot + 1;
      F := PerfectGroup(IsPermGroup, m, i);
      t := Runtime();
      mx := List(ConjugacyClassesMaximalSubgroups(F), c -> m / Size(Representative(c)));
      AppendTo(LOG, "P ", m, " ", i, " perfect=", IsPerfectGroup(F), " size=", Size(F), " deg=", NrMovedPoints(F),
            " Z=", Size(Centre(F)), " maxidx=", Set(mx), " ms=", Runtime()-t, "\n");
    od;
  fi;
od;
AppendTo(LOG, "TOTAL ", tot, "\n");
AppendTo(LOG, "DONE\n");
QUIT;
