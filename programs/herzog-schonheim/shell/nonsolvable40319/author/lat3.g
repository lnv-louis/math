LOG := "lat3.log";
PrintTo(LOG, "");
ORDS := [];
for m in [40001..50000] do
  if m <> 43008 then
    for i in [1..NumberPerfectGroups(m)] do Add(ORDS, [m, i]); od;
  fi;
od;
Read("latbody.g");
