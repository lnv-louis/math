LOG := "bs5.log"; PrintTo(LOG, "");
A5 := AlternatingGroup(5);
L := Action(SL(2,7), NormedRowVectors(GF(7)^2), OnLines);
PG := Action(GL(2,7), NormedRowVectors(GF(7)^2), OnLines);
G := Intersection(DirectProduct(SymmetricGroup(5), PG), AlternatingGroup(13));
NAME := "diag (S5xPGL(2,7)) meet A13";
Read("bstar_body.g");
QUIT;
