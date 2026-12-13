# Diagnose "noD": enumerate Ham cycles of Cay(K/G'; B) by DFS, tally voltage in N / not in N, covering.
Read("p3/p3.g");
Reset(GlobalMersenneTwister, 5); Reset(GlobalRandomSource, 5);
DiagD := function(G, B, hb, N, budget, maxcyc)
  local Kb, L, labs, imgs, start, path, lab, used, cnt, tally, rec_, ncyc;
  Kb := Subgroup(Image(hb), List(B, b -> Image(hb, b))); L := Size(Kb);
  labs := Set(Concatenation(B, List(B, b -> b^-1))); imgs := List(labs, x -> Image(hb, x));
  start := One(Image(hb)); path := [start]; lab := []; used := [start]; cnt := 0;
  tally := rec(inN := 0, notN := 0, notNcov := 0, inNcov := 0); ncyc := 0;
  rec_ := function()
    local i, nx, w, cov;
    if cnt > budget or ncyc >= maxcyc then return; fi;
    cnt := cnt + 1;
    if Length(path) = L then
      for i in [1..Length(labs)] do
        if path[L]*imgs[i] = start then
          w := Concatenation(lab, [labs[i]]); ncyc := ncyc + 1;
          cov := ForAll(B, s -> s in w or s^-1 in w);
          if Product(w) in N then tally.inN := tally.inN + 1; if cov then tally.inNcov := tally.inNcov+1; fi;
          else tally.notN := tally.notN + 1; if cov then tally.notNcov := tally.notNcov+1; fi; fi;
        fi;
      od;
      return;
    fi;
    for i in Shuffle([1..Length(labs)]) do
      nx := path[Length(path)]*imgs[i];
      if not nx in used then
        Add(path, nx); Add(lab, labs[i]); AddSet(used, nx);
        rec_();
        Remove(path); Remove(lab); RemoveSet(used, nx);
      fi;
    od;
  end;
  rec_();
  tally.nodes := cnt; tally.L := L;
  return tally;
end;
RandTight := function(G, P, A, k, tries)
  local e1, e2, i, S, ps, as;
  e1 := Embedding(G, 1); e2 := Embedding(G, 2);
  for i in [1..tries] do
    ps := List([1..k], j -> Random(P)); as := List([1..k], j -> Random(A));
    if Size(Subgroup(A, as)) <> Size(A) then continue; fi;
    S := List([1..k], j -> Image(e1, ps[j]) * Image(e2, as[j]));
    if IsTight(G, P, S) = true then return S; fi;
  od;
  return fail;
end;
for id in [27, 30] do
  P := SmallGroup(32, id); A := ElementaryAbelianGroup(3^5); G := DirectProduct(P, A);
  S := RandTight(G, P, A, 5, 20000);
  vec := MakeV(G, P); D := DerivedSubgroup(G); zs := Filtered(Elements(D), x -> x <> One(G));
  hb := NaturalHomomorphismByNormalSubgroup(G, D);
  for zi in [1..3] do
    z := zs[zi]; Lm := Lemma52i(G, S, z, vec, 3);
    if Lm = fail or Length(Lm.B) < 3 then continue; fi;
    B := S{Lm.B}; N := Subgroup(G, [z]);
    Print("32#", id, " z", zi, " B=", Lm.B, " Bvec=", List(B, vec), " comms(B)=", List(Combinations(B,2), p -> Position(zs, Comm(p[1],p[2]))),
          " sq(B) in G'? ", List(B, b -> Position(Concatenation([One(G)], zs), Image(Projection(G,1), b)^2)), "\n");
    Print("   ", DiagD(G, B, hb, N, 3000000, 2000), "\n");
  od;
od;
QUIT;
