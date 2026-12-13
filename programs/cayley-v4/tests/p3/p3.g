# P3: tight case of PROOF.md (Prop 5.1 + Lemma 5.2) run end to end.
# Run from v4central/ (twotier.g reads construct.g by relative path).
Read("twotier.g");   # construct.g + FindD

# --- V = P/Phi(P) coordinates of the P-part ---
MakeV := function(G, P)
  local pr, ph, F, pc;
  pr := Projection(G, 1);
  ph := NaturalHomomorphismByNormalSubgroup(P, FrattiniSubgroup(P));
  F := Image(ph); pc := Pcgs(F);
  return x -> List(ExponentsOfPcElement(pc, Image(ph, Image(pr, x))), e -> e*Z(2));
end;

IsTight := function(G, P, S)
  local pr, i, T;
  pr := Projection(G, 1);
  if Size(Subgroup(G, S)) <> Size(G) then return "nogen"; fi;
  for i in [1..Length(S)] do
    T := S{Difference([1..Length(S)], [i])};
    if Size(Subgroup(G, T)) = Size(G) then return "redundant"; fi;
    if Size(Subgroup(P, List(T, t -> Image(pr, t)))) <> Size(P) then return "Pess"; fi;
  od;
  for i in Combinations([1..Length(S)], 2) do
    if Comm(S[i[1]], S[i[2]]) = One(G) then return "commpair"; fi;
  od;
  return true;
end;

Components := function(S, z)
  local n, p, f, i, j, out, r;
  n := Length(S); p := [1..n];
  f := function(x) while p[x] <> x do x := p[x]; od; return x; end;
  for i in [1..n] do for j in [i+1..n] do
    if Comm(S[i], S[j]) = z then p[f(i)] := f(j); fi;
  od; od;
  out := [];
  for i in [1..n] do r := f(i);
    j := PositionProperty(out, c -> f(c[1]) = r);
    if j = fail then Add(out, [i]); else Add(out[j], i); fi;
  od;
  return out;
end;

# Lemma 5.2 branch (i) for one z. Returns rec(B := index list, how := ...) or fail.
Lemma52i := function(G, S, z, vec, d)
  local C, reps, sp, fs, f, B, a, b;
  C := Components(S, z);
  if Length(C) = 1 then
    for a in [1..Length(S)] do for b in [a+1..Length(S)] do
      if Comm(S[a], S[b]) <> z then return rec(B := [a, b], how := "k=1", comps := C); fi;
    od; od;
    return fail;
  fi;
  for reps in Cartesian(C) do
    if RankMat(List(reps, r -> vec(S[r]))) < d then
      # hyperplane U = ker f containing all reps (first such f)
      fs := Filtered(Tuples(GF(2), d), t -> not IsZero(t));
      f := First(fs, t -> ForAll(reps, r -> IsZero(vec(S[r]) * t)));
      B := Filtered([1..Length(S)], i -> IsZero(vec(S[i]) * f));
      return rec(B := B, how := Concatenation("k=", String(Length(C))), comps := C, reps := reps, f := f);
    fi;
  od;
  return fail;
end;

CheckProp51 := function(G, S, z, B, vec, d)
  local R, grew, o;
  if not ForAny(Combinations(B, 2), p -> Comm(S[p[1]], S[p[2]]) <> z) then return "cond1"; fi;
  if RankMat(List(B, i -> vec(S[i]))) >= d then return "cond2"; fi;
  R := ShallowCopy(B); grew := true;
  while grew do grew := false;
    for o in [1..Length(S)] do
      if not o in R and ForAny(R, r -> Comm(S[o], S[r]) = z) then Add(R, o); grew := true; fi;
    od;
  od;
  if Length(R) <> Length(S) then return "cond3"; fi;
  return true;
end;

# Warnsdorff-heuristic search with random tie-breaks and restarts for a Hamiltonian cycle
# in Cay(K/G'; B) whose voltage (word evaluated in G) lies outside N and which uses every label.
# (Plain DFS FindD of twotier.g finds no Ham cycle at all in 3e6 nodes when |K/G'| = 108.)
FindDW := function(G, B, hb, N, attempts)
  local Kb, L, labs, imgs, start, a, path, lab, used, cur, cand, deg, best, i, j, nx, w, k, stats;
  Kb := Subgroup(Image(hb), List(B, b -> Image(hb, b))); L := Size(Kb);
  labs := Set(Concatenation(B, List(B, b -> b^-1))); imgs := List(labs, x -> Image(hb, x));
  start := One(Image(hb)); stats := [0, 0];
  for a in [1..attempts] do
    path := [start]; lab := []; used := [start]; cur := start;
    while Length(path) < L do
      cand := Filtered([1..Length(labs)], i -> not cur*imgs[i] in used);
      if cand = [] then break; fi;
      deg := List(cand, i -> Number(imgs, g -> not cur*imgs[i]*g in used));
      best := Minimum(deg);
      i := Random(cand{Filtered([1..Length(cand)], j -> deg[j] = best)});
      nx := cur*imgs[i]; Add(path, nx); Add(lab, labs[i]); AddSet(used, nx); cur := nx;
    od;
    if Length(path) < L then continue; fi;
    stats[1] := stats[1] + 1;
    for k in [1..Length(labs)] do
      if cur*imgs[k] = start then
        w := Concatenation(lab, [labs[k]]);
        if not Product(w) in N and ForAll(B, s -> s in w or s^-1 in w) then
          Print("#FindDW ok: attempt ", a, "\n"); return w; fi;
        stats[2] := stats[2] + 1;
      fi;
    od;
  od;
  Print("#FindDW fail: hamPaths=", stats[1], " closedButVoltInN=", stats[2], "\n");
  return fail;
end;

# Prop 5.1 construction. Returns rec with log, or a failure string.
BuildProp51 := function(G, S, z, Bi)
  local Dp, N, hom, Q, B, hb, a, b, pr, D, w, x, j, C, H, Hs, v, cur, R, s, t, m, good, p, ps, ms, vexp, evenseen;
  Dp := DerivedSubgroup(G);
  N := Subgroup(G, [z]); hom := NaturalHomomorphismByNormalSubgroup(G, N); Q := Image(hom);
  B := S{Bi};
  H := Subgroup(Q, List(B, s -> Image(hom, s)));
  if Length(B) = 2 then
    if Comm(B[1], B[2]) in N then return "base pair commutator in N"; fi;
    C := CombCycle(G, B[1], B[2], hom, Dp);
  else
    hb := NaturalHomomorphismByNormalSubgroup(G, Dp);
    D := FindD(G, B, hb, N, 200000);
    if D = fail then D := FindDW(G, B, hb, N, 20000); fi;
    if D = fail then return "noD"; fi;
    w := Concatenation(D, D); x := One(Q); C := rec(v := [], l := w);
    for j in [1..Length(w)] do Add(C.v, x); x := x*Image(hom, w[j]); od;
    if x <> One(Q) then return "D2 not closed"; fi;
  fi;
  if not IsHamQ(C, Size(H), hom) then Error("base not Ham"); fi;
  v := Product(C.l);
  if v <> One(G) then Error("base voltage not e"); fi;
  cur := ShallowCopy(B); R := Filtered(S, s -> not s in B);
  ms := []; evenseen := false;
  while R <> [] do
    s := First(R, s -> ForAny(cur, t -> Comm(s, t) = z));
    if s = fail then return "no chain order"; fi;
    t := First(cur, t -> Comm(s, t) = z);
    Hs := ClosureGroup(H, Image(hom, s));
    m := Size(Hs) / Size(H);
    if m < 2 then Error("m<2"); fi;
    # usable edges: label class of the z-partner t (type 1)
    good := [];
    for p in [1..Length(C.l)] do
      if C.l[p] = t or C.l[p] = t^-1 then Add(good, [p, 1]); fi;
    od;
    ps := EdgeSeq(good, m-1, (m-1) mod 2);
    if ps = fail then return Concatenation("noseq at level ", String(Length(ms)+1)); fi;
    C := ChainExtend(C, s, m, ps, hom);
    if not IsHamQ(C, Size(Hs), hom) then Error("level not Ham"); fi;
    vexp := v^m * z^(m-1);
    v := Product(C.l);
    if v <> vexp then Error("voltage formula fails"); fi;
    if m mod 2 = 0 then evenseen := true; fi;
    Add(ms, [Position(S, s), Position(S, t), m]);
    Add(cur, s); R := Filtered(R, u -> u <> s); H := Hs;
  od;
  if Size(H) <> Size(Q) then Error("not all of Q"); fi;
  if not IsHamQ(C, Size(Q), hom) then Error("final not Ham in Q"); fi;
  if Product(C.l) <> z then return Concatenation("voltage not z, evenlevel=", String(evenseen)); fi;
  if not IsHamLift(C, G) then Error("lift not Ham in G"); fi;
  if not ForAll(C.l, x -> x in S or x^-1 in S) then Error("label outside S^{+-1}"); fi;
  return rec(levels := ms, len := Length(C.l), even := evenseen);
end;

# full pipeline on one tight S: every z for which branch (i) applies
RunTight := function(G, P, S, out)
  local vec, d, D, zs, z, zi, L, ok, r, res, nz, line;
  vec := MakeV(G, P); d := RankPGroup(P);
  D := DerivedSubgroup(G); zs := Filtered(Elements(D), x -> x <> One(G));
  nz := 0; res := [];
  for zi in [1..3] do
    z := zs[zi];
    L := Lemma52i(G, S, z, vec, d);
    if L = fail then Add(res, Concatenation("z", String(zi), ":(i)fails")); continue; fi;
    ok := CheckProp51(G, S, z, L.B, vec, d);
    if ok <> true then Add(res, Concatenation("z", String(zi), ":", ok)); continue; fi;
    r := BuildProp51(G, S, z, L.B);
    if IsString(r) then
      Add(res, Concatenation("z", String(zi), " ", L.how, " B=", String(L.B), " FAIL ", r));
    else
      nz := nz + 1;
      Add(res, Concatenation("z", String(zi), " ", L.how, " |B|=", String(Length(L.B)), " B=", String(L.B),
          " levels(s,partner,m)=", String(r.levels), " OK"));
    fi;
  od;
  return rec(nok := nz, res := res);
end;

CommIdx := function(G, S)
  local zs;
  zs := Filtered(Elements(DerivedSubgroup(G)), x -> x <> One(G));
  return List(Combinations([1..Length(S)], 2), p -> Position(zs, Comm(S[p[1]], S[p[2]])));
end;

# S as [P-exponents | A-exponents] per element
SStr := function(G, P, S)
  local p1, p2, A;
  p1 := Projection(G, 1); p2 := Projection(G, 2); A := Image(p2);
  return JoinStringsWithSeparator(List(S, x -> Concatenation(
    JoinStringsWithSeparator(List(ExponentsOfPcElement(Pcgs(P), Image(p1, x)), String), ""), ".",
    JoinStringsWithSeparator(List(ExponentsOfPcElement(Pcgs(A), Image(p2, x)), String), ""))), ",");
end;
