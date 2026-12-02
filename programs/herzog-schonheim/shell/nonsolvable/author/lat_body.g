SizeScreen([8192,24]);
# All proper subgroup indices (full lattice) of perfect groups in LIST.
for p in LIST do
  m := p[1]; i := p[2];
  F := PerfectGroup(IsPermGroup, m, i);
  t := Runtime();
  cc := ConjugacyClassesSubgroups(F);
  idx := Filtered(Set(List(cc, c -> m / Size(Representative(c)))), d -> d > 1);
  Print("L ", m, " ", i, " classes=", Length(cc), " ms=", Runtime() - t, " idx=", idx, "\n");
od;
Print("DONE\n");
QUIT;
