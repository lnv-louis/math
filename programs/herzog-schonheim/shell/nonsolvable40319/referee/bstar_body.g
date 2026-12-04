# expects G (perm group), LOG, NAME. Writes subgroup classes and the pairs (i,j) with H_i K_j = G.
SizeScreen([8192,24]);
t := Runtime();
cc := ConjugacyClassesSubgroups(G);
n := Size(G);
reps := List(cc, Representative);
sz := List(reps, Size);
AppendTo(LOG, "GROUP ", NAME, " size=", n, " ncls=", Length(cc), " ms=", Runtime()-t, "\n");
D := DerivedSeriesOfGroup(G); Fi := D[Length(D)];
AppendTo(LOG, "RESIDUUM size=", Size(Fi), "\n");
for i in [1..Length(cc)] do
  AppendTo(LOG, "C ", i, " ", sz[i], " normal=", IsNormal(G, reps[i]), " len=", Size(cc[i]), "\n");
od;
# HK = G iff |H||K| = |G||H n K|; necessary: [G:K] divides |H| and [G:H] divides |K|
npairs := 0;
for i in [1..Length(cc)] do
  for j in [i..Length(cc)] do
    if i <> j and IsInt(sz[i] / (n / sz[j])) and IsInt(sz[j] / (n / sz[i])) then
      npairs := npairs + 1;
      if sz[i] * sz[j] = n * Size(Intersection(reps[i], reps[j])) then
        AppendTo(LOG, "INC ", i, " ", j, "\n");
      fi;
    fi;
  od;
od;
AppendTo(LOG, "TESTED ", npairs, " ms=", Runtime()-t, "\nDONE\n");
