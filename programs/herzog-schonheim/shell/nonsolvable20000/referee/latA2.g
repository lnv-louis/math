LOG := "latA2.log";
PrintTo(LOG, "");
ORDS := [];
for m in [2689..7600] do
  for i in [1..NumberPerfectGroups(m)] do Add(ORDS, [m, i]); od;
od;
Read("lat_body.g");
