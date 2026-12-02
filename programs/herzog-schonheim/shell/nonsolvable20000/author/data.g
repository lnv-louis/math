# data.g: structure data for the 21 open pairs (NONSOLVABLE20000.md).
# For each perfect F: |Z(F)|, |Aut(F)| and its primes, Lambda(F) = proper subgroup indices
# (full lattice, ConjugacyClassesSubgroups).  Output: data.log (in this folder).
LOG := "data.log";
PrintTo(LOG, "# data.g output\n");
ids := [[960,1],[960,2],[1920,1],[1920,2],[1920,3],[1920,5],[1920,6],[1920,7],[2160,1],[14520,1],[10080,1]];
for id in ids do
  FF := Image(IsomorphismPermGroup(PerfectGroup(id[1], id[2])));
  t := Runtime();
  zs := Size(Centre(FF));
  if id[1] <> 10080 then
    aut := Size(AutomorphismGroup(FF));
    autp := Set(Factors(aut));
  else
    aut := -1; autp := [];
  fi;
  cls := ConjugacyClassesSubgroups(FF);
  lam := Set(List(cls, c -> Index(FF, Representative(c))));
  lam := Filtered(lam, x -> x > 1);
  o2 := Size(PCore(FF, 2));
  AppendTo(LOG, "- {id: \"", id[1], "#", id[2], "\", order: ", Size(FF), ", Z: ", zs,
    ", O2: ", o2, ", Aut: ", aut, ", Aut_primes: ", autp, ", nclasses: ", Length(cls),
    ", Lambda: ", lam, ", ms: ", Runtime() - t, "}\n");
od;
QUIT;
