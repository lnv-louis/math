# expects LOG, ORDS (list of [m,i]) bound; writes full-lattice proper index sets
SizeScreen([8192,24]);
for pr in ORDS do
  m := pr[1]; i := pr[2];
  F := PerfectGroup(IsPermGroup, m, i);
  t := Runtime();
  cc := ConjugacyClassesSubgroups(F);
  idx := Filtered(Set(List(cc, c -> m / Size(Representative(c)))), d -> d > 1);
  AppendTo(LOG, "L ", m, " ", i, " perfect=", IsPerfectGroup(F), " size=", Size(F), " ncls=", Length(cc),
           " ms=", Runtime()-t, " idx=", idx, "\n");
od;
AppendTo(LOG, "DONE\n");
QUIT;
