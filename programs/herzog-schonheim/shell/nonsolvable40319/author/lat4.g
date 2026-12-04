LOG := "lat4.log";
PrintTo(LOG, "");
ORDS := [];
for m in [50001..60000] do
  for i in [1..NumberPerfectGroups(m)] do Add(ORDS, [m, i]); od;
od;
Read("latbody.g");
