# 5-element tight sets: impossible in P x C3^4 (Remark C counting: |S| <= d(A) = 4),
# so test them in P x C3^5 (order 7776). Usage (from v4central/): gap -q -o 1g p3/run_p3_5.g
Read("p3/p3.g");
Reset(GlobalMersenneTwister, 5); Reset(GlobalRandomSource, 5);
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
for id in [27..35] do
  P := SmallGroup(32, id); A := ElementaryAbelianGroup(3^5); G := DirectProduct(P, A);
  for k in [1..2] do
    S := RandTight(G, P, A, 5, 20000);
    if S = fail then Print("ROW5 32#", id, " rand", k, " none found\n"); continue; fi;
    r := RunTight(G, P, S, 0);
    Print("ROW5 32#", id, " rand", k, " |S|=5 comms=", CommIdx(G, S), " S=", SStr(G, P, S), " tight=true zOK=", r.nok, "/3\n");
    for x in r.res do Print("   ", x, "\n"); od;
  od;
od;
Print("DONE\n");
QUIT;
