# Theorem cuts for order 192, and binding of the exported permutations to SmallGroup ids.
# usage: python3 -B mkgapperms.py permsub192.txt perms.g; then gap -q cut192.g (perms.g in the current directory)
# Prints "cut <id> <rule>" for every SmallGroup(192,i): abelian (Chen-Quimpo), kw (G' cyclic of prime-power order,
# Keating-Witte), m2p (|G'| = 2p, p odd prime, Morris 2018), residual (checked by computer).
rest := [];
for i in [1..NrSmallGroups(192)] do
  G := SmallGroup(192, i); D := DerivedSubgroup(G); d := Size(D);
  if d = 1 then r := "abelian";
  elif IsCyclic(D) and IsPrimePowerInt(d) then r := "kw";
  elif d mod 2 = 0 and IsPrimeInt(d/2) and d/2 > 2 then r := "m2p";
  else r := "residual"; Add(rest, i); fi;
  Print("cut ", i, " ", r, "\n");
od;
Read("perms.g");
bad := [];
for x in PERMS do
  pl := List(x[2], PermList);
  if Length(Set(pl)) <> 192 or not IsOne(pl[1]) then Add(bad, x[1]); continue; fi;
  H := Group(pl);
  if Size(H) <> 192 or IdGroup(H) <> [192, x[1]] then Add(bad, x[1]); fi;
od;
Print("PERMIDS ", Length(PERMS), " bad ", Length(bad), " ids_equal_residual ", List(PERMS, x -> x[1]) = rest, "\n");
QUIT;
