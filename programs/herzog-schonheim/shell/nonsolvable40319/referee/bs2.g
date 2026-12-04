LOG := "bs2.log"; PrintTo(LOG, "");
A5 := AlternatingGroup(5);
L := Action(SL(2,7), NormedRowVectors(GF(7)^2), OnLines);
PG := Action(GL(2,7), NormedRowVectors(GF(7)^2), OnLines);
G := DirectProduct(A5, L, CyclicGroup(IsPermGroup, 2));
NAME := "FxC2";
Read("bstar_body.g");
QUIT;
