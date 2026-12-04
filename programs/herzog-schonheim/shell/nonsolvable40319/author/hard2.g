SizeScreen([8192,24]);
# (30240, 10080#1): the only G is F x C3 (Out(F) = C2 x C2, Z(F) = 1). Same record format as hard.g.
LOG := "hard2.log";
PrintTo(LOG, "");
Read("dump.g");
a5 := AlternatingGroup(5);
l32 := Action(SL(3,2), Filtered(Elements(GF(2)^3), v -> not IsZero(v)), OnRight);
F2 := PerfectGroup(IsPermGroup, 10080, 1);
D := DirectProduct(a5, l32);
A := AutomorphismGroup(F2);
AppendTo(LOG, "ID10080#1 iso_A5xL32=", IsomorphismGroups(F2, D) <> fail, " |Aut F|=", Size(A),
         " |Out F|=", Size(A) / 10080, " |Z(F)|=", Size(Centre(F2)), "\n");
G := DirectProduct(a5, l32, CyclicGroup(IsPermGroup, 3));
Dump("10080#1xC3", G, [PerfectResiduum(G)], false);
AppendTo(LOG, "DONE\n");
QUIT;
