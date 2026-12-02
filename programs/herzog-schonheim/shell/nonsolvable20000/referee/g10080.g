SizeScreen([8192,24]);
# second source for Lambda(10080#1): explicit A5 x L3(2), isomorphism test, cyclic-extension lattice
LOG := "g10080.log";
PrintTo(LOG, "");
G := DirectProduct(AlternatingGroup(5), PSL(3,2));
F := PerfectGroup(IsPermGroup, 10080, 1);
AppendTo(LOG, "iso(A5xL3(2), Perf(10080,1)) = ", IsomorphismGroups(G, F) <> fail, "\n");
lat := LatticeByCyclicExtension(G);
cc := ConjugacyClassesSubgroups(lat);
idx := Filtered(Set(List(cc, c -> 10080 / Size(Representative(c)))), d -> d > 1);
AppendTo(LOG, "CYC ncls=", Length(cc), " n=", Length(idx), " idx=", idx, "\n");
AppendTo(LOG, "DONE\n");
QUIT;
