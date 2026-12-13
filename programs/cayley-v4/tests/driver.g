Read("construct.g");

# plan: returns rec or fail. ord = [a,b,s3,...,sl]
PlanFor := function(G, S, z, ord, hom)
  local Q, l, j, sig, prev, types, lam, cm, m, Hs, Hprev, ach, plan, reach, newreach, v, x, X, Tj, L, pars;
  Q := Image(hom); l := Length(ord);
  Hprev := Subgroup(Q, List(ord{[1,2]}, s -> Image(hom, s)));
  reach := [ [0, []] ];  # list of [voltage parity, list of X_j]
  for j in [3..l] do
    sig := ord[j]; prev := ord{[1..j-1]};
    Tj := [];
    for lam in prev do
      cm := Comm(sig, lam);
      if cm = One(G) then AddSet(Tj, 0); elif cm = z then AddSet(Tj, 1); fi;
    od;
    if Tj = [] then return fail; fi;
    Hs := Subgroup(Q, List(ord{[1..j]}, s -> Image(hom, s)));
    m := Size(Hs)/Size(Hprev); L := m - 1;
    if L = 0 then pars := [0];
    elif Length(Tj) = 2 then pars := [0,1];
    elif L = 1 then pars := Tj;
    elif Tj = [1] then pars := [L mod 2];
    else pars := [0]; fi;
    newreach := [];
    for x in reach do for X in pars do
      v := (m*x[1] + X) mod 2;
      if not ForAny(newreach, y -> y[1] = v) then Add(newreach, [v, Concatenation(x[2], [X])]); fi;
    od; od;
    reach := newreach; Hprev := Hs;
  od;
  x := First(reach, y -> y[1] = 1);
  if x = fail then return fail; fi;
  return rec(ord := ord, X := x[2]);
end;

BuildFor := function(G, S, z, plan, hom)
  local Q, C, j, sig, prev, good, p, cm, m, Hs, Hprev, ps, ord;
  Q := Image(hom); ord := plan.ord;
  C := CombCycle(G, ord[1], ord[2], hom, DerivedSubgroup(G));
  Hprev := Subgroup(Q, List(ord{[1,2]}, s -> Image(hom, s)));
  if not IsHamQ(C, Size(Hprev), hom) then Error("comb not Ham"); fi;
  for j in [3..Length(ord)] do
    sig := ord[j]; prev := ord{[1..j-1]};
    Hs := Subgroup(Q, List(ord{[1..j]}, s -> Image(hom, s)));
    m := Size(Hs)/Size(Hprev);
    good := [];
    for p in [1..Length(C.l)] do
      if C.l[p] in prev or C.l[p]^-1 in prev then
        cm := Comm(sig, C.l[p]);
        if cm = One(G) then Add(good, [p,0]); elif cm = z then Add(good, [p,1]); fi;
      fi;
    od;
    ps := EdgeSeq(good, m-1, plan.X[j-2]);
    if ps = fail then return fail; fi;
    C := ChainExtend(C, sig, m, ps, hom);
    if not IsHamQ(C, Size(Hs), hom) then Error("level not Ham"); fi;
    Hprev := Hs;
  od;
  return C;
end;

TryAll := function(G, S)
  local D, z, N, hom, a, b, rest, perm, ord, plan, C, i, j, R;
  D := DerivedSubgroup(G);
  for z in Filtered(Elements(D), x -> x <> One(G)) do
    N := Subgroup(G, [z]); hom := NaturalHomomorphismByNormalSubgroup(G, N);
    for i in [1..Length(S)] do for j in [1..Length(S)] do
      if i <> j and not Comm(S[i], S[j]) in N then
        a := S[i]; b := S[j];
        R := Filtered(S, s -> s <> a and s <> b);
        for perm in PermutationsList(R) do
          ord := Concatenation([a,b], perm);
          plan := PlanFor(G, S, z, ord, hom);
          if plan <> fail then
            C := BuildFor(G, S, z, plan, hom);
            if C <> fail then
              if Volt(C) <> z then Error("voltage mismatch"); fi;
              if not IsHamLift(C, G) then Error("lift not Ham"); fi;
              return rec(z := z, ord := ord, X := plan.X);
            fi;
          fi;
        od;
      fi;
    od; od;
  od;
  return fail;
end;

RandIrr := function(G)
  local S, s, T;
  S := [];
  while Size(Subgroup(G, S)) < Size(G) do Add(S, Random(G)); od;
  S := Set(S); S := Filtered(S, s -> s <> One(G));
  # remove redundant in random order
  for s in Shuffle(ShallowCopy(S)) do
    T := Filtered(S, x -> x <> s);
    if T <> [] and Size(Subgroup(G, T)) = Size(G) then S := T; fi;
  od;
  # remove s if s^-1 also there
  return S;
end;
