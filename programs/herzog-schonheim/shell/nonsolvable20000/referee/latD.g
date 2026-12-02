LOG := "latD.log";
PrintTo(LOG, "");
ORDS := [[15120,1]];
for m in [15121..20000] do
  for i in [1..NumberPerfectGroups(m)] do Add(ORDS, [m, i]); od;
od;
Read("lat_body2.g");
