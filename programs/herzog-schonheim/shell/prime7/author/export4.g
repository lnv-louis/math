# Round 2 independent check, part 1 (GAP): export all subgroups of A5xC4 and A5xC2^2.
# Output: one file per group; line 1 = element count, then one line per subgroup (positions, 0-based,
# in the list Elements(G) sorted by GAP).
Export := function(G, fname)
  local els, subs, out, K;
  els := AsSSortedList(G);
  subs := Flat(List(ConjugacyClassesSubgroups(G), AsList));
  out := OutputTextFile(fname, false);
  SetPrintFormattingStatus(out, false);
  AppendTo(out, Size(G), " ", Length(subs), "\n");
  for K in subs do
    AppendTo(out, JoinStringsWithSeparator(List(AsSSortedList(K), x -> String(Position(els, x) - 1)), " "), "\n");
  od;
  # multiplication table as rows (needed for cosets): row i = positions of els[i]*els[j]
  for K in [1..Size(G)] do
    AppendTo(out, JoinStringsWithSeparator(List(els, y -> String(Position(els, els[K]*y) - 1)), " "), "\n");
  od;
  CloseStream(out);
  Print(fname, ": order ", Size(G), ", subgroups ", Length(subs), "\n");
end;
dir := "./";  # run from prime7/author/
A5 := AlternatingGroup(5);
Export(DirectProduct(A5, CyclicGroup(IsPermGroup, 4)), Concatenation(dir, "A5xC4.sub"));
Export(DirectProduct(A5, Group((6,7), (8,9))), Concatenation(dir, "A5xV4.sub"));
QUIT;
