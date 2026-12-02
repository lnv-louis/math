# Perfect groups of order <= 20160 (GAP perfect-groups library): maximal-subgroup indices,
# centre size, and order of F/Rad(F).
for n in [60..20160] do
  np := NumberPerfectGroups(n);
  if np = fail then Print("MISSING ", n, "\n"); continue; fi;
  for i in [1..np] do
    F := PerfectGroup(IsPermGroup, n, i);
    mx := Set(List(MaximalSubgroupClassReps(F), H -> n / Size(H)));
    Print("P ", n, " ", i, " Z=", Size(Centre(F)), " top=", n / Size(RadicalGroup(F)), " max=", mx, "\n");
  od;
od;
QUIT;
