# P1: twotier.g (Theorem B construction) on SmallGroup(96,167..175) and (160,181..189),
# 15 random irredundant S each; tally case tags. Usage (from v4central/): gap -q -o 1g p3/run_p1.g
Read("driver.g");    # RandIrr (and construct.g)
Read("twotier.g");   # ChooseOuter, FindD, RunTwoTier
Read("p3/p3.g");     # FindDW (fallback only; tagged)
Reset(GlobalMersenneTwister, 1); Reset(GlobalRandomSource, 1);
FindD0 := FindD; USEDW := false;
FindD := function(G, B, hb, N, budget)
  local D;
  D := FindD0(G, B, hb, N, budget);
  if D = fail then USEDW := true; D := FindDW(G, B, hb, N, 20000); fi;
  return D;
end;
TALLY := rec();
for pr in Concatenation(List([167..175], i -> [96, i]), List([181..189], i -> [160, i])) do
  G := SmallGroup(pr[1], pr[2]);
  if IdGroup(DerivedSubgroup(G)) <> [4,2] or not IsSubset(Centre(G), DerivedSubgroup(G)) then
    Print("P1 ", pr, " not V4-central\n"); continue; fi;
  tags := [];
  for k in [1..15] do
    S := RandIrr(G); USEDW := false;
    t := RunTwoTier(G, S);
    if USEDW then t := Concatenation(t, "+DW"); fi;
    Add(tags, t);
    if not IsBound(TALLY.(t)) then TALLY.(t) := 0; fi; TALLY.(t) := TALLY.(t) + 1;
  od;
  Print("P1 ", pr, " ", Collected(tags), "\n");
od;
Print("TALLY ", TALLY, "\n");
QUIT;
