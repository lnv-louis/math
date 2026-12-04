# sanity check: HK = G test with K replaced by a random conjugate K^g, H by H^h; count disagreements per group
SizeScreen([8192,24]);
LOG := "bstar_conj.log"; PrintTo(LOG, "");
Reset(GlobalMersenneTwister, 2741);
A5 := AlternatingGroup(5);
L := Action(SL(2,7), NormedRowVectors(GF(7)^2), OnLines);
PG := Action(GL(2,7), NormedRowVectors(GF(7)^2), OnLines);
SL27 := Image(IsomorphismPermGroup(SL(2,7)));
GLIST := [DirectProduct(A5, SL27), DirectProduct(A5, L, CyclicGroup(IsPermGroup, 2)), DirectProduct(SymmetricGroup(5), L),
       DirectProduct(A5, PG), Intersection(DirectProduct(SymmetricGroup(5), PG), AlternatingGroup(13)),
       DirectProduct(A5, L, CyclicGroup(IsPermGroup, 3))];
for k in [1..6] do
  G := GLIST[k]; n := Size(G);
  cc := ConjugacyClassesSubgroups(G);
  reps := List(cc, Representative); sz := List(reps, Size);
  inc1 := 0; inc2 := 0; dis := 0;
  for i in [1..Length(cc)] do for j in [i+1..Length(cc)] do
    if IsInt(sz[i] / (n / sz[j])) and IsInt(sz[j] / (n / sz[i])) then
      a := sz[i] * sz[j] = n * Size(Intersection(reps[i], reps[j]));
      b := sz[i] * sz[j] = n * Size(Intersection(reps[i]^Random(G), reps[j]^Random(G)));
      if a then inc1 := inc1 + 1; fi; if b then inc2 := inc2 + 1; fi; if a <> b then dis := dis + 1; fi;
    fi;
  od; od;
  AppendTo(LOG, "group ", k, " ncls=", Length(cc), " INC(reps)=", inc1, " INC(random conjugates)=", inc2, " disagreements=", dis, "\n");
od;
AppendTo(LOG, "DONE\n");
QUIT;
