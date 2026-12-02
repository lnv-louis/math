LOG := "latC.log";
PrintTo(LOG, "");
ORDS := [];
for m in [12001..20000] do
  for i in [1..NumberPerfectGroups(m)] do Add(ORDS, [m, i]); od;
od;
Read("lat_body.g");
