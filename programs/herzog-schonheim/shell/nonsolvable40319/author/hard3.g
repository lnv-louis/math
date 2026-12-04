SizeScreen([8192,24]);
# Second computation of the compatibility relation for the five groups of hard.g: K replaced by a random
# conjugate for every pair (seeded). Same record format.
LOG := "hard3.log";
PrintTo(LOG, "");
Reset(GlobalMersenneTwister, 20160);
Read("dump.g");
F := PerfectGroup(IsPermGroup, 20160, 1);
ns := NormalSubgroups(F);
N1 := First(ns, N -> Size(N) = 60);
N2 := First(ns, N -> Size(N) = 336);
Dump("20160#1", F, [N1, N2], true);
a5 := AlternatingGroup(5); s5 := SymmetricGroup(5);
l32 := Action(SL(3,2), Filtered(Elements(GF(2)^3), v -> not IsZero(v)), OnRight);
pgl := Image(IsomorphismPermGroup(PGL(2,7)));
W := DirectProduct(s5, pgl);
e1 := Embedding(W, 1); e2 := Embedding(W, 2);
G4 := Filtered(NormalSubgroups(W), N -> Index(W, N) = 2 and
        not IsSubset(N, Image(e1, s5)) and not IsSubset(N, Image(e2, pgl)))[1];
Dump("10080#1xC2", DirectProduct(a5, l32, CyclicGroup(IsPermGroup, 2)), [], true);
Dump("S5xL32", DirectProduct(s5, l32), [], true);
Dump("A5xPGL27", DirectProduct(a5, pgl), [], true);
Dump("diag", G4, [], true);
AppendTo(LOG, "DONE\n");
QUIT;
