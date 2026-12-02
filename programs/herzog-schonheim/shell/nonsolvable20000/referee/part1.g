SizeScreen([8192,24]);
LOG := "part1.log";
PrintTo(LOG, "");
Fs := [[960,1],[960,2],[1920,1],[1920,2],[1920,3],[1920,5],[1920,6],[1920,7],[2160,1]];
for pr in Fs do
  F := PerfectGroup(IsPermGroup, pr[1], pr[2]);
  A := AutomorphismGroup(F);
  AppendTo(LOG, "AUT ", pr[1], " ", pr[2], " |Aut|=", Size(A), " factors=", Collected(Factors(Size(A))),
     " |Z|=", Size(Centre(F)), "\n");
od;
pairs := [[960,1,7],[960,2,7],[960,1,11],[960,2,11],[960,1,13],[960,2,13],[960,1,17],[960,2,17],[960,1,19],[960,2,19],
          [1920,1,7],[1920,2,7],[1920,3,7],[1920,5,7],[1920,6,7],[1920,7,7],[2160,1,7]];
for pr in pairs do
  F := PerfectGroup(IsPermGroup, pr[1], pr[2]);
  G := DirectProduct(F, CyclicGroup(IsPermGroup, pr[3]));
  n := Size(G);
  cc := ConjugacyClassesSubgroups(G);
  idx := Filtered(Set(List(cc, c -> n / Size(Representative(c)))), d -> d > 1);
  AppendTo(LOG, "LG ", pr[1], " ", pr[2], " ", pr[3], " n=", n, " ncls=", Length(cc), " idx=", idx, "\n");
od;
AppendTo(LOG, "DONE\n");
QUIT;
