# gour.g: Lambda(A5 x L3(2)) by Goursat's lemma, without the lattice of the product.
# Subgroups of A x B <-> (A2 <| A1 <= A, B2 <| B1 <= B, A1/A2 ~ B1/B2); order |A1|*|B2|.
# Index = |A||B| / (|A1||B2|).  Uses only the (small) lattices of A5 and L3(2) and
# normal subgroups of their subgroups; isomorphism of quotients via IdGroup.
LOG := "gour.log";
A := AlternatingGroup(5);
B := PSL(3, 2);
secs := function(X)
  # list of [ |X1|, |X2|, IdGroup(X1/X2) ] over classes of X1 <= X and all normal X2 of X1
  local res, c, X1, X2;
  res := [];
  for c in ConjugacyClassesSubgroups(X) do
    X1 := Representative(c);
    for X2 in NormalSubgroups(X1) do
      Add(res, [Size(X1), Size(X2), IdGroup(X1 / X2)]);
    od;
  od;
  return Set(res);
end;
SA := secs(A);
SB := secs(B);
idx := [];
for a in SA do
  for b in SB do
    if a[3] = b[3] then
      AddSet(idx, Size(A) * Size(B) / (a[1] * b[2]));
    fi;
  od;
od;
idx := Filtered(idx, x -> x > 1);
PrintTo(LOG, "GOUR ", JoinStringsWithSeparator(List(idx, String), ","), "\n");
AppendTo(LOG, "# sections A5: ", Length(SA), ", L3(2): ", Length(SB), ", indices: ", Length(idx), "\n");
QUIT;
