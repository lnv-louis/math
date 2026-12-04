# structure checks for rule B*: 10080#1, its F.2 and F x C3 overgroups; identification of 20160#1..3
SizeScreen([8192,24]);
LOG := "struct.log";
PrintTo(LOG, "");
A5 := AlternatingGroup(5);
L := Action(SL(2,7), NormedRowVectors(GF(7)^2), OnLines);   # PSL(2,7) = L3(2) on 8 points
F := PerfectGroup(IsPermGroup, 10080, 1);
FX := DirectProduct(A5, L);
AppendTo(LOG, "10080#1 iso A5xL3(2): ", IsomorphismGroups(F, FX) <> fail, "\n");
AppendTo(LOG, "Z(F)=", Size(Centre(FX)), " |Aut F|=", Size(AutomorphismGroup(FX)), "\n");
au := AutomorphismGroup(FX);
inn := InnerAutomorphismsAutomorphismGroup(au);
AppendTo(LOG, "Out F = ", StructureDescription(au / inn), "\n");
S5 := SymmetricGroup(5);
PG := Action(GL(2,7), NormedRowVectors(GF(7)^2), OnLines);  # PGL(2,7) on 8 points
AppendTo(LOG, "|PGL(2,7)|=", Size(PG), " PSL=PGL meet A8: ", Size(Intersection(PG, AlternatingGroup(8))) = 168, "\n");
SPG := DirectProduct(S5, PG);   # on 13 points
Gs := rec();
Gs.FxC2 := DirectProduct(A5, L, CyclicGroup(IsPermGroup, 2));
Gs.S5xL := DirectProduct(S5, L);
Gs.A5xPGL := DirectProduct(A5, PG);
Gs.diag := Intersection(SPG, AlternatingGroup(13));
Gs.FxC3 := DirectProduct(A5, L, CyclicGroup(IsPermGroup, 3));
for nm in RecNames(Gs) do
  G := Gs.(nm);
  DS := DerivedSeriesOfGroup(G); RR := DS[Length(DS)];
  i2 := Filtered(NormalSubgroups(G), N -> Index(G, N) in [2, 3]);
  AppendTo(LOG, nm, " size=", Size(G), " residuum=", Size(RR), " residuum iso F: ", IsomorphismGroups(RR, FX) <> fail,
     " C_G(res)=", Size(Centralizer(G, RR)), " normal subgroups of index 2/3: ", List(i2, N -> Index(G, N)),
     " G/res=", StructureDescription(G / RR), "\n");
od;
nms := ["FxC2", "S5xL", "A5xPGL", "diag"];
for a in [1..4] do for b in [a+1..4] do
  AppendTo(LOG, "iso ", nms[a], " ", nms[b], ": ", IsomorphismGroups(Gs.(nms[a]), Gs.(nms[b])) <> fail, "\n");
od; od;
SL27 := Image(IsomorphismPermGroup(SL(2,7)));
FY := DirectProduct(A5, SL27);
for i in [1..3] do
  PP := PerfectGroup(IsPermGroup, 20160, i);
  AppendTo(LOG, "20160#", i, " iso A5xSL(2,7): ", IsomorphismGroups(PP, FY) <> fail, " Z=", Size(Centre(PP)),
     " normal sizes=", SortedList(List(NormalSubgroups(PP), Size)), "\n");
od;
AppendTo(LOG, "DONE\n");
QUIT;
