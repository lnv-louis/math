LOG := "lat1.log";
PrintTo(LOG, "");
ORDS := [];
for m in [20001..40000] do
  if not m in [21504, 30720] then
    for i in [1..NumberPerfectGroups(m)] do Add(ORDS, [m, i]); od;
  fi;
od;
Read("latbody.g");
