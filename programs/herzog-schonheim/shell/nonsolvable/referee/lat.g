SizeScreen([8192,24]);
# referee: perfect groups of order <= 6719, library completeness, full-lattice proper indices
bad := Filtered([1..6719], m -> NumberPerfectGroups(m) = fail);
Print("FAILORDERS ", bad, "\n");
for m in [2..6719] do
  k := NumberPerfectGroups(m);
  if k <> fail and k > 0 then
    for i in [1..k] do
      F := PerfectGroup(IsPermGroup, m, i);
      t := Runtime();
      cc := ConjugacyClassesSubgroups(F);
      idx := Filtered(Set(List(cc, c -> m / Size(Representative(c)))), d -> d > 1);
      Print("L ", m, " ", i, " perfect=", IsPerfectGroup(F), " size=", Size(F), " ncls=", Length(cc), " ms=", Runtime()-t, " idx=", idx, "\n");
    od;
  fi;
od;
Print("DONE\n");
QUIT;
