# Subgroup index sets of all nonsolvable perfect groups F with |F| dividing an uncovered order.
orders := [1440, 2160, 2880, 3240, 4032, 4320];
PrintTo("perfect_idx.py", "IDX = {}\n");
for n in [60..4320] do
  if ForAny(orders, o -> o mod n = 0) then
    for i in [1..NumberPerfectGroups(n)] do
      F := PerfectGroup(IsPermGroup, n, i);
      S := Set(List(ConjugacyClassesSubgroups(F), c -> Index(F, Representative(c))));
      AppendTo("perfect_idx.py", "IDX[(", n, ",", i, ")] = ", S, "  # ", StructureDescription(F), "\n");
      Print(n, " ", i, " done\n");
    od;
  fi;
od;
QUIT;
