# Referee export: group multiplication table + all subgroups (with class id).
# Output: <name>.dat containing one Python literal [n, table, [[cls, [pos..]], ...]]
# positions are 0-based in AsSSortedList(G).
Export := function(G, name)
  local els, n, tab, ccs, subs, i, H, out, fn;
  els := AsSSortedList(G);
  n := Length(els);
  tab := List(els, x -> List(els, y -> Position(els, x*y) - 1));
  ccs := ConjugacyClassesSubgroups(G);
  subs := [];
  for i in [1..Length(ccs)] do
    for H in AsList(ccs[i]) do
      Add(subs, [i, List(AsSSortedList(H), h -> Position(els, h) - 1)]);
    od;
  od;
  fn := Concatenation("", name, ".dat");
  out := OutputTextFile(fn, false);
  SetPrintFormattingStatus(out, false);
  PrintTo(out, [n, tab, subs]);
  CloseStream(out);
  Print(name, " order ", n, " subgroups ", Length(subs), " classes ", Length(ccs), "\n");
end;

Export(AlternatingGroup(5), "A5");
Export(Image(IsomorphismPermGroup(SL(2,5))), "SL25");
Export(SymmetricGroup(4), "S4");
Export(SymmetricGroup(5), "S5");
Export(AlternatingGroup(6), "A6");
QUIT;
