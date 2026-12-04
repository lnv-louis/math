SizeScreen([8192,24]);
# Second lattice source for the B* groups: LatticeByCyclicExtension vs ConjugacyClassesSubgroups.
# Compares the sorted list of class indices (one entry per conjugacy class).
LOG := "lattcheck.log";
PrintTo(LOG, "");
Cmp := function(name, G)
  local t, a, b;
  t := Runtime();
  a := SortedList(List(ConjugacyClassesSubgroups(G), c -> Size(G) / Size(Representative(c))));
  b := SortedList(List(ConjugacyClassesSubgroups(LatticeByCyclicExtension(G)), c -> Size(G) / Size(Representative(c))));
  AppendTo(LOG, "CMP ", name, " ncls=", Length(a), " ncls_cyclicext=", Length(b), " equal=", a = b, " ms=", Runtime() - t, "\n");
end;
a5 := AlternatingGroup(5); s5 := SymmetricGroup(5);
l32 := Action(SL(3,2), Filtered(Elements(GF(2)^3), v -> not IsZero(v)), OnRight);
pgl := Image(IsomorphismPermGroup(PGL(2,7)));
W := DirectProduct(s5, pgl);
e1 := Embedding(W, 1); e2 := Embedding(W, 2);
G4 := Filtered(NormalSubgroups(W), N -> Index(W, N) = 2 and
        not IsSubset(N, Image(e1, s5)) and not IsSubset(N, Image(e2, pgl)))[1];
Cmp("20160#1", PerfectGroup(IsPermGroup, 20160, 1));
Cmp("A5xPGL27", DirectProduct(a5, pgl));
Cmp("diag", G4);
Cmp("S5xL32", DirectProduct(s5, l32));
Cmp("10080#1xC2", DirectProduct(a5, l32, CyclicGroup(IsPermGroup, 2)));
Cmp("10080#1xC3", DirectProduct(a5, l32, CyclicGroup(IsPermGroup, 3)));
AppendTo(LOG, "DONE\n");
QUIT;
