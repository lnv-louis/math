LOG := "latB.log";
PrintTo(LOG, "");
ORDS := [];
for m in [7601..12000] do
  for i in [1..NumberPerfectGroups(m)] do Add(ORDS, [m, i]); od;
od;
Read("lat_body.g");
