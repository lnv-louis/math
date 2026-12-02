# For each target order n: every perfect group F (order m | n, m > 1) from the perfect-group library,
# with Idx(F) = set of indices of ALL subgroups (full lattice).
targets := [1440, 2160, 2880, 3240, 4032, 4320];
ms := Set(Concatenation(List(targets, n -> Filtered(DivisorsInt(n), m -> m > 1 and NumberPerfectGroups(m) > 0))));
PrintTo("perf_idx.py", "IDX = {}\n");
for m in ms do
  for i in [1..NumberPerfectGroups(m)] do
    F := PerfectGroup(IsPermGroup, m, i);
    idx := Set(List(ConjugacyClassesSubgroups(F), c -> Index(F, Representative(c))));
    AppendTo("perf_idx.py", "IDX[(", m, ",", i, ")] = ", idx, "  # ", StructureDescription(F), "\n");
    Print(m, " ", i, " ", StructureDescription(F), " nidx=", Length(idx), "\n");
  od;
od;
QUIT;
