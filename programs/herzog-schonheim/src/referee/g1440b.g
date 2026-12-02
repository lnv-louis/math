ids := IdsOfAllSmallGroups(1440, IsSolvableGroup, false);
no15 := [];; has45 := [];
for id in ids do
  G := SmallGroup(id);
  cl := ConjugacyClasses(G);
  if not ForAny(cl, c -> Order(Representative(c)) = 15) then Add(no15, id[2]); fi;
  # subgroup of order 45 exists iff some element y of order 5 has 9 | |C_G(y)|
  if ForAny(cl, c -> Order(Representative(c)) = 5 and Size(Centralizer(G, Representative(c))) mod 9 = 0) then Add(has45, id[2]); fi;
od;
Print("no15 ", no15, "\nhas45 ", has45, "\n");
QUIT;
