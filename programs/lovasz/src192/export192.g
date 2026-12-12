# usage: Read then ExportOrder(N, ids, tag). Exports non-abelian SmallGroup(N,i) data.
ExportOrder := function(N, ids, tag)
  local out, pout, i, G, L, n, T, inv, cls, ncls, reps, A, gensC, P, orbs, oidx, o, r1, S, sorbs, sidx, iso, pl, deg, x, j, k, ag, line;
  out := OutputTextFile(Concatenation("grp",String(N),"_",tag,".txt"),false);
  pout := OutputTextFile(Concatenation("perm",String(N),"_",tag,".txt"),false);
  SetPrintFormattingStatus(out,false); SetPrintFormattingStatus(pout,false);
  for i in ids do
    G := SmallGroup(N,i);
    if IsAbelian(G) then continue; fi;
    L := AsSSortedList(G); n := Length(L);
    if not IsOne(L[1]) then Error("id"); fi;
    AppendTo(out,"G ",i," ",n,"\n");
    for j in [1..n] do
      AppendTo(out, JoinStringsWithSeparator(List(L, y->String(PositionSorted(L, L[j]*y)-1))," "),"\n");
    od;
    inv := List(L, y->PositionSorted(L, y^-1));
    AppendTo(out, JoinStringsWithSeparator(List(inv, y->String(y-1))," "),"\n");
    cls := []; ncls := 0; reps := [];
    for j in [1..n] do
      if inv[j] < j then cls[j] := cls[inv[j]]; else ncls := ncls+1; cls[j] := ncls; Add(reps,j); fi;
    od;
    AppendTo(out, ncls, "\n", JoinStringsWithSeparator(List(reps, y->String(y-1))," "),"\n");
    A := AutomorphismGroup(G);
    gensC := List(GeneratorsOfGroup(A), a -> PermList(List(reps, r -> cls[PositionSorted(L, Image(a, L[r]))])));
    P := Group(gensC, ());
    orbs := List(OrbitsDomain(P, [1..ncls]), Set); SortBy(orbs, Minimum);
    oidx := []; for k in [1..Length(orbs)] do for x in orbs[k] do oidx[x] := k-1; od; od;
    AppendTo(out, Size(A), " ", Length(orbs), "\n", JoinStringsWithSeparator(List(oidx,String)," "),"\n");
    for o in orbs do
      r1 := Minimum(o);
      S := Stabilizer(P, r1);
      sorbs := List(OrbitsDomain(S, [1..ncls]), Set); SortBy(sorbs, Minimum);
      sidx := []; for k in [1..Length(sorbs)] do for x in sorbs[k] do sidx[x] := k-1; od; od;
      AppendTo(out, r1-1, " ", JoinStringsWithSeparator(List(sidx,String)," "),"\n");
    od;
    iso := IsomorphismPermGroup(G);
    pl := List(L, y->Image(iso,y)); deg := LargestMovedPoint(Image(iso));
    AppendTo(pout,"G ",i," ",n," ",deg,"\n");
    for x in pl do AppendTo(pout, JoinStringsWithSeparator(List([1..deg], k->String(k^x - 1))," "),"\n"); od;
  od;
  CloseStream(out); CloseStream(pout);
end;

