LOG := "bs1.log"; PrintTo(LOG, "");
A5 := AlternatingGroup(5);
SL27 := Image(IsomorphismPermGroup(SL(2,7)));
G := DirectProduct(A5, SL27);
NAME := Concatenation("A5xSL(2,7) iso 20160#1=", String(IsomorphismGroups(G, PerfectGroup(IsPermGroup, 20160, 1)) <> fail));
Read("bstar_body.g");
QUIT;
