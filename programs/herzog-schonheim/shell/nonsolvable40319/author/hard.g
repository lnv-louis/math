SizeScreen([8192,24]);
# Hard pairs at 20160 and 30240. For each group G: subgroup classes, index, containment of named normal
# subgroups, and the class-level compatibility relation  comp(H,K) <=> |H||K| < |G||H cap K|  (i.e. HK <> G).
# Writes one record per group to hard.log.
LOG := "hard.log";
PrintTo(LOG, "");
Dump := function(name, G, normals)
  local cc, reps, n, idx, i, j, row, t, cont, N;
  t := Runtime();
  cc := ConjugacyClassesSubgroups(G);
  reps := List(cc, Representative);
  n := Length(reps);
  idx := List(reps, H -> Size(G) / Size(H));
  AppendTo(LOG, "G ", name, " size=", Size(G), " ncls=", n, " perfect_radical_size=", Size(PerfectResiduum(G)), "\n");
  AppendTo(LOG, "IDX ", idx, "\n");
  for N in normals do
    cont := List(reps, H -> IsSubset(H, N));
    AppendTo(LOG, "CONT ", Size(N), " ", JoinStringsWithSeparator(List(cont, function(x) if x then return "1"; else return "0"; fi; end), ""), "\n");
  od;
  for i in [1..n] do
    row := [];
    for j in [i+1..n] do
      if Size(reps[i]) * Size(reps[j]) < Size(G) * Size(Intersection(reps[i], reps[j])) then Add(row, 1);
      else Add(row, 0); fi;
    od;
    AppendTo(LOG, "R ", i, " ", JoinStringsWithSeparator(List(row, String), ""), "\n");
  od;
  AppendTo(LOG, "END ", name, " ms=", Runtime() - t, "\n");
end;

# --- 20160#1: identify as A5 x SL(2,7)
F := PerfectGroup(IsPermGroup, 20160, 1);
ns := NormalSubgroups(F);
N1 := First(ns, N -> Size(N) = 60);
N2 := First(ns, N -> Size(N) = 336);
AppendTo(LOG, "ID20160#1 sizes_of_normals=", List(ns, Size), " N1simple=", IsSimple(N1),
         " IdN2=", IdGroup(N2), " IdSL27=", IdGroup(SL(2,7)), " meet=", Size(Intersection(N1, N2)),
         " prod=", Size(N1) * Size(N2), "\n");
Dump("20160#1", F, [N1, N2]);

# --- 10080#1 and its four index-2 overgroups
F2 := PerfectGroup(IsPermGroup, 10080, 1);
a5 := AlternatingGroup(5); s5 := SymmetricGroup(5);
l32 := Action(SL(3,2), Filtered(Elements(GF(2)^3), v -> not IsZero(v)), OnRight);   # L3(2) on 7 points
pgl := Image(IsomorphismPermGroup(PGL(2,7)));                                     # PGL(2,7)
D := DirectProduct(a5, l32);
AppendTo(LOG, "ID10080#1 iso_A5xL32=", IsomorphismGroups(F2, D) <> fail, "\n");
G1 := DirectProduct(a5, l32, CyclicGroup(IsPermGroup, 2));
G2 := DirectProduct(s5, l32);
G3 := DirectProduct(a5, pgl);
W := DirectProduct(s5, pgl);
e1 := Embedding(W, 1); e2 := Embedding(W, 2); p1 := Projection(W, 1); p2 := Projection(W, 2);
pglsoc := DerivedSubgroup(pgl);
G4 := Filtered(NormalSubgroups(W), N -> Index(W, N) = 2 and
        not IsSubset(N, Image(e1, s5)) and not IsSubset(N, Image(e2, pgl)))[1];
for pr in [["10080#1xC2", G1], ["S5xL32", G2], ["A5xPGL27", G3], ["diag", G4]] do
  AppendTo(LOG, "CHECK ", pr[1], " size=", Size(pr[2]), " residuum_iso_10080#1=",
           IsomorphismGroups(PerfectResiduum(pr[2]), D) <> fail, "\n");
od;
Dump("10080#1xC2", G1, [PerfectResiduum(G1)]);
Dump("S5xL32", G2, [PerfectResiduum(G2)]);
Dump("A5xPGL27", G3, [PerfectResiduum(G3)]);
Dump("diag", G4, [PerfectResiduum(G4)]);
AppendTo(LOG, "DONE\n");
QUIT;
