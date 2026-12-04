SizeScreen([8192,24]);
# library completeness for 20001..NMAX, and perfect groups there with maximal-subgroup indices
LOG := "perf1.log";
NMAX := 60000;
PrintTo(LOG, "");
bad := Filtered([20001..NMAX], m -> NumberPerfectGroups(m) = fail);
AppendTo(LOG, "FAILORDERS ", bad, "\n");
tot := 0;
for m in [20001..NMAX] do
  k := NumberPerfectGroups(m);
  if k <> fail and k > 0 then
    AppendTo(LOG, "N ", m, " ", k, "\n");
    tot := tot + k;
  fi;
od;
AppendTo(LOG, "TOTAL ", tot, "\n");
AppendTo(LOG, "DONE\n");
QUIT;
