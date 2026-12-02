# Referee export: for each Q, multiplication table and every subgroup (with class id and rep flag).
dir := "./";  # run from prime7/referee/
WriteGroup := function(G, name, full)
  local elms, n, out, i, j, cc, k, H, rep, s;
  elms := AsSSortedList(G);
  n := Length(elms);
  out := OutputTextFile(Concatenation(dir, name, ".dat"), false);
  SetPrintFormattingStatus(out, false);
  AppendTo(out, "N ", n, "\n");
  if full then
    for i in [1..n] do
      s := List([1..n], j -> PositionSorted(elms, elms[i]*elms[j]) - 1);
      AppendTo(out, "M ", JoinStringsWithSeparator(List(s, String), " "), "\n");
    od;
  fi;
  cc := ConjugacyClassesSubgroups(G);
  for k in [1..Length(cc)] do
    rep := Representative(cc[k]);
    if full then
      for H in AsList(cc[k]) do
        s := List(AsSSortedList(H), x -> PositionSorted(elms, x) - 1);
        AppendTo(out, "S ", k, " ", (H = rep), " ", Index(G, H), " ",
                 JoinStringsWithSeparator(List(s, String), " "), "\n");
      od;
    else
      AppendTo(out, "C ", k, " ", Size(cc[k]), " ", Index(G, rep), "\n");
    fi;
  od;
  CloseStream(out);
  Print(name, " order ", n, " classes ", Length(cc), "\n");
end;
C := n -> CyclicGroup(IsPermGroup, n);
A5 := AlternatingGroup(5);
WriteGroup(A5, "A5", true);
WriteGroup(Image(IsomorphismPermGroup(SL(2,5))), "SL25", true);
WriteGroup(SymmetricGroup(5), "S5", true);
WriteGroup(DirectProduct(A5, C(2)), "A5xC2", true);
WriteGroup(DirectProduct(A5, C(3)), "A5xC3", true);
WriteGroup(DirectProduct(A5, C(5)), "A5xC5", true);
WriteGroup(DirectProduct(A5, C(4)), "A5xC4", true);
WriteGroup(DirectProduct(A5, C(2), C(2)), "A5xV4", true);
WriteGroup(AlternatingGroup(6), "A6", false);
QUIT;
