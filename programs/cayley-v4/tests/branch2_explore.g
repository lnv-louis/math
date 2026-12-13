# Branch 2: G' = V4, |G:C_G(G')| = 2. For random irredundant S, does some pair have [s,t] = z0 (z0 = G' meet Z)?
IsIrr2 := function(G, S) return ForAll([1..Length(S)], i -> Subgroup(G, S{Difference([1..Length(S)],[i])}) <> G); end;
RandIrr := function(G)
  local S, x, i, changed;
  S := [];
  while Subgroup(G, S) <> G do x := Random(G); if not x in Subgroup(G,S) then Add(S, x); fi; od;
  changed := true;
  while changed do changed := false;
    for i in [1..Length(S)] do
      if Subgroup(G, S{Difference([1..Length(S)],[i])}) = G then Remove(S, i); changed := true; break; fi;
    od;
  od;
  return S;
end;
for n in [32, 64, 96] do
  for id in [1..NrSmallGroups(n)] do
    G := SmallGroup(n, id); D := DerivedSubgroup(G);
    if IdGroup(D) <> [4,2] then continue; fi;
    C := Centralizer(G, D);
    if Index(G, C) <> 2 then continue; fi;
    z0 := First(Elements(Intersection(D, Centre(G))), x -> x <> One(G));
    bad := 0; tot := 0;
    for r in [1..40] do
      S := RandIrr(G); tot := tot + 1;
      if not ForAny(Combinations(S, 2), p -> Comm(p[1], p[2]) = z0) then
        bad := bad + 1;
        if bad = 1 then Print("  no-z0 example ", [n,id], " |S|=", Length(S), " comms=", List(Combinations(S,2), p -> Position(Elements(D), Comm(p[1],p[2]))), " z0pos=", Position(Elements(D), z0), "\n"); fi;
      fi;
    od;
    Print([n, id], " k=2 nilpotent=", IsNilpotentGroup(G), " sets=", tot, " no-z0-pair=", bad, "\n");
  od;
od;
QUIT;
