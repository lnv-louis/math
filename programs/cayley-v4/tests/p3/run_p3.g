# Driver for P3. Usage (from v4central/): gap -q -o 1g p3/run_p3.g
Read("p3/p3.g");
Reset(GlobalMersenneTwister, 20261213); Reset(GlobalRandomSource, 20261213);

RandTight := function(G, P, A, k, tries)
  local e1, e2, i, S, ps, as;
  e1 := Embedding(G, 1); e2 := Embedding(G, 2);
  for i in [1..tries] do
    ps := List([1..k], j -> Random(P));
    as := List([1..k], j -> Random(A));
    if Size(Subgroup(A, as)) <> Size(A) then continue; fi;
    S := List([1..k], j -> Image(e1, ps[j]) * Image(e2, as[j]));
    if IsTight(G, P, S) = true then return S; fi;
  od;
  return fail;
end;

Canon := function(G, P, A)
  local e1, e2, xs, cs, i, g;
  e1 := Embedding(G, 1); e2 := Embedding(G, 2);
  g := Pcgs(A);
  for i in [1..20000] do
    xs := List([1..3], j -> Random(P));
    cs := [Comm(xs[1], xs[2]), Comm(xs[1], xs[3]), Comm(xs[2], xs[3])];
    if not One(P) in cs and Size(Set(cs)) = 3 and Size(Subgroup(P, xs)) = Size(P) then
      return Concatenation(List([1, 2, 3], j -> Image(e1, xs[j]) * Image(e2, g[j])),
             [Image(e1, xs[1]*xs[2]*xs[3]) * Image(e2, g[4])]);
    fi;
  od;
  return fail;
end;

# ---- main ----
NRAND := 5;
for id in [27..35] do
  P := SmallGroup(32, id); A := ElementaryAbelianGroup(81); G := DirectProduct(P, A);
  if IdGroup(DerivedSubgroup(P)) <> [4,2] or not IsSubset(Centre(P), DerivedSubgroup(P)) then
    Print("ROW 32#", id, " not V4-central\n"); continue; fi;
  S := Canon(G, P, A);
  if S = fail then Print("ROW 32#", id, " canon: no triple found\n"); continue; fi;
  t := IsTight(G, P, S);
  if t <> true then Print("ROW 32#", id, " canon tight=", t, "\n"); continue; fi;
  r := RunTight(G, P, S, 0);
  Print("ROW 32#", id, " canon |S|=4 comms=", CommIdx(G, S), " S=", SStr(G, P, S), " tight=true zOK=", r.nok, "/3\n");
  for x in r.res do Print("   ", x, "\n"); od;
  for k in [1..NRAND] do
    S := RandTight(G, P, A, 4, 5000);
    if S = fail then Print("ROW 32#", id, " rand", k, " none found\n"); continue; fi;
    r := RunTight(G, P, S, 0);
    Print("ROW 32#", id, " rand", k, " |S|=4 comms=", CommIdx(G, S), " S=", SStr(G, P, S), " tight=true zOK=", r.nok, "/3\n");
    for x in r.res do Print("   ", x, "\n"); od;
  od;
od;
# empirical side check: no 5-element tight set in P x C3^4 (Remark C count says none)
for id in [27..35] do
  P := SmallGroup(32, id); A := ElementaryAbelianGroup(81); G := DirectProduct(P, A);
  Print("TIGHT5 32#", id, " found=", RandTight(G, P, A, 5, 2000) <> fail, "\n");
od;
Print("DONE\n");
QUIT;
