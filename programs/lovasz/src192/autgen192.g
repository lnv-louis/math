# Aut(G) generators as permutations of AsSSortedList(G) indices (0-based), same order as grp192_*.txt.
AutGen := function(ids, fname)
  local out, i, G, L, A, a;
  out := OutputTextFile(fname, false); SetPrintFormattingStatus(out,false);
  for i in ids do
    G := SmallGroup(192,i); L := AsSSortedList(G); A := AutomorphismGroup(G);
    AppendTo(out, "A ", i, " ", Size(A), " ", Length(GeneratorsOfGroup(A)), "\n");
    for a in GeneratorsOfGroup(A) do
      AppendTo(out, JoinStringsWithSeparator(List(L, x -> String(PositionSorted(L, Image(a,x)) - 1)), " "), "\n");
    od;
  od;
  CloseStream(out);
end;
