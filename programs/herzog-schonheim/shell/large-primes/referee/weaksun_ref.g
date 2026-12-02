# Referee falsification probe: weak Sun bound |U x_j L_j| >= (7/8)|G| dens(U [G:L_j]Z)
# on groups with core A5 / SL(2,5) and a prime 11. Random families + hill climbing
# seeded at index patterns of the bad A5 antichains (and their x11 lifts).
Dens := function(D)
  local M, c, k;
  M := Lcm(D); c := 0;
  for k in [0..M-1] do
    if ForAny(D, d -> k mod d = 0) then c := c + 1; fi;
  od;
  return c / M;
end;

ProbeWS := function(G, name, seed, nrand, nclimb)
  local rs, els, n, subs, idx, F, Ratio, RandCoset, fam, r, minr, fails, nbelow1, i, j,
        bad, seedidx, pool, step, cand, rc, t0, cnt, Fam3;
  rs := RandomSource(IsMersenneTwister, seed);
  els := AsSSortedList(G); n := Length(els);
  subs := Filtered(Concatenation(List(ConjugacyClassesSubgroups(G), AsList)), H -> Size(H) < n);
  subs := List(subs, H -> [n / Size(H), AsSSortedList(H)]);
  F := Last(DerivedSeries(G));
  Ratio := function(fam)
    local U, D;
    U := Union(List(fam, c -> c[2]));
    D := Set(List(fam, c -> c[1]));
    return Length(U) / (n * Dens(D));
  end;
  RandCoset := function(pool)
    local s, x;
    s := Random(rs, pool); x := Random(rs, els);
    return [s[1], Set(List(s[2], h -> x * h))];
  end;
  minr := infinity; fails := 0; nbelow1 := 0; cnt := 0;
  # 1. uniform random families
  for i in [1..nrand] do
    fam := List([1..Random(rs, [2..6])], j -> RandCoset(subs));
    r := Ratio(fam); cnt := cnt + 1;
    if r < 1 then nbelow1 := nbelow1 + 1; fi;
    if r < 7/8 then fails := fails + 1; fi;
    minr := Minimum(minr, r);
  od;
  Print(name, " |G|=", n, " core=", StructureDescription(F), " subgroups=", Length(subs),
        " uniform: ", nrand, " fams, below1=", nbelow1, " fails(<7/8)=", fails, " min=", minr, "\n");
  # 2. hill climbing seeded at bad A5 index patterns and their x11 lifts
  bad := [[12,20,30],[12,15,20],[10,12,15],[6,15,20],[6,10,15],[24,30,40],[20,24,30],[24,40,60]];
  for i in [1..nclimb] do
    seedidx := Random(rs, bad);
    seedidx := List(seedidx, d -> d * Random(rs, [1, 1, 11]));
    pool := List(seedidx, d -> Filtered(subs, s -> s[1] = d));
    if ForAny(pool, p -> p = []) then continue; fi;
    fam := List(pool, p -> RandCoset(p));
    r := Ratio(fam);
    for step in [1..150] do
      j := Random(rs, [1..Length(fam)]);
      cand := ShallowCopy(fam);
      cand[j] := RandCoset(pool[j]);
      rc := Ratio(cand); cnt := cnt + 1;
      if rc < 1 then nbelow1 := nbelow1 + 1; fi;
      if rc < 7/8 then fails := fails + 1; fi;
      if rc <= r then fam := cand; r := rc; fi;
    od;
    minr := Minimum(minr, r);
  od;
  Print(name, " total families evaluated=", cnt, " below1=", nbelow1, " fails(<7/8)=", fails, " min ratio=", minr, "\n");
end;

ProbeWS(DirectProduct(AlternatingGroup(5), CyclicGroup(IsPermGroup, 11)), "A5xC11", 4101, 3000, 300);
ProbeWS(DirectProduct(Image(IsomorphismPermGroup(SL(2,5))), CyclicGroup(IsPermGroup, 11)), "SL25xC11", 4102, 2000, 200);
ProbeWS(DirectProduct(SymmetricGroup(5), CyclicGroup(IsPermGroup, 11)), "S5xC11", 4103, 2000, 200);
QUIT;
