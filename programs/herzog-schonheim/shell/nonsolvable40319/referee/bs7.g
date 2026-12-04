# control group for the B* searches: S5 x S3 (small lattice), E = {G}
LOG := "bs7.log"; PrintTo(LOG, "");
G := DirectProduct(SymmetricGroup(5), SymmetricGroup(3));
NAME := "S5xS3";
Read("bstar_body.g");
QUIT;
