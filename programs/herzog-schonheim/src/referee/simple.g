S := [];
for n in [2..5000] do
  if not IsPrimeInt(n) then
    for i in [1..NumberPerfectGroups(n)] do
      if IsSimpleGroup(PerfectGroup(IsPermGroup, n, i)) then Add(S, n); fi;
    od;
  fi;
od;
Print("SIMPLE ", S, "\n");
cand := Filtered([1440..5000], n -> ForAny(S, s -> n mod s = 0));
Print("NCAND ", Length(cand), "\n");
Print("CAND ", cand, "\n");
# perfect group library availability check for orders up to 5000
Print("PERFAVAIL ", ForAll([1..5000], n -> NumberPerfectGroups(n) <> fail), "\n");
QUIT;
