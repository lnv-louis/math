# Test of the construction used in PROOF.md (Cases I and II):
#   base C0 = FGL-double of a covering Ham cycle D in Cay(K/G'; B) with Pi(D) notin N,
#   then ONE outer level with the outer element c and the prescribed edge sequence.
Read("construct.g");

# DFS for a Hamiltonian cycle in Cay(Kb; B) (Kb = K/G', abelian) that covers B^{+-1}
# and whose voltage (word evaluated in G) lies outside N. Returns list of labels (G elts).
FindD := function(G, B, hb, N, budget)
  local Kb, L, labs, imgs, start, path, lab, used, found, cnt, rec_;
  Kb := Subgroup(Image(hb), List(B, b -> Image(hb, b)));
  L := Size(Kb);
  labs := Concatenation(B, List(B, b -> b^-1));
  labs := Set(labs);
  imgs := List(labs, x -> Image(hb, x));
  start := One(Image(hb));
  path := [start]; lab := []; used := [start]; found := fail; cnt := 0;
  rec_ := function()
    local i, nx, w, ok, s;
    if found <> fail or cnt > budget then return; fi;
    cnt := cnt + 1;
    if Length(path) = L then
      for i in [1..Length(labs)] do
        if path[L]*imgs[i] = start then
          w := Concatenation(lab, [labs[i]]);
          ok := not Product(w) in N;
          if not ForAll(B, s -> s in w or s^-1 in w) then ok := false; fi;
          if ok then found := w; return; fi;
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
        if found <> fail then return; fi;
      fi;
    od;
  end;
  rec_();
  return found;
end;

# choose outer element and z per the case analysis of PROOF.md section 4
ChooseOuter := function(G, S)
  local beta, nz, c, t, u, z, zs, B, pairsOK, Dp, hasP, Sm, x;
  beta := function(x, y) return Comm(x, y); end;
  Dp := DerivedSubgroup(G);
  # P-essential: removing c, P-parts of the rest do not generate P  <=> index |G:<S\c>G'| even
  hasP := function(c) return (Size(G)/Size(ClosureGroup(Dp, Filtered(S, s -> s <> c)))) mod 2 = 0; end;
  pairsOK := function(B, z) return ForAny(B, a -> ForAny(B, b -> not beta(a,b) in [One(G), z])); end;
  for c in S do
    zs := Set(Filtered(List(S, s -> beta(c, s)), x -> x <> One(G)));
    if zs = [] then continue; fi;   # central
    B := Filtered(S, s -> s <> c);
    u := ForAny(B, s -> beta(c, s) = One(G));
    if hasP(c) or u then
      for z in zs do
        if pairsOK(B, z) then return rec(c := c, z := z, case := Concatenation(String(hasP(c)), "/", String(u))); fi;
      od;
      # S\{c} pairwise commuting: outer d with beta(c,d) = z
      if ForAll(B, a -> ForAll(B, b -> beta(a,b) = One(G))) then
        x := First(B, d -> beta(c, d) <> One(G));
        return rec(c := x, z := beta(c, x), case := "dvariant");
      fi;
    fi;
  od;
  return fail;   # hard class
end;

RunTwoTier := function(G, S)
  local ch, c, z, N, hom, B, Dp, hb, D, Q, K, C0, x, j, w, r, good, p, cm, X, ps, v0, par, C;
  ch := ChooseOuter(G, S);
  if ch = fail then return "hard"; fi;
  c := ch.c; z := ch.z; Dp := DerivedSubgroup(G);
  N := Subgroup(G, [z]); hom := NaturalHomomorphismByNormalSubgroup(G, N); Q := Image(hom);
  hb := NaturalHomomorphismByNormalSubgroup(G, Dp);
  B := Filtered(S, s -> s <> c);
  D := FindD(G, B, hb, N, 200000);
  if D = fail then return "noD"; fi;
  w := Concatenation(D, D);
  x := One(Q); C0 := rec(v := [], l := w);
  for j in [1..Length(w)] do Add(C0.v, x); x := x*Image(hom, w[j]); od;
  K := Subgroup(Q, List(B, b -> Image(hom, b)));
  if x <> One(Q) or not IsHamQ(C0, Size(K), hom) then Error("C0 not Ham in K/N"); fi;
  v0 := Product(C0.l);
  if not v0 in N then Error("v0 not in N"); fi;
  r := Size(Q)/Size(K);
  good := [];
  for p in [1..Length(C0.l)] do
    cm := Comm(c, C0.l[p]);
    if cm = One(G) then Add(good, [p, 0]); elif cm = z then Add(good, [p, 1]); fi;
  od;
  # need total voltage z: v0^r * z^X = z  => X = 1 + r*[v0<>1] mod 2
  if v0 = One(G) then par := 1; else par := (1 + r) mod 2; fi;
  ps := EdgeSeq(good, r-1, par);
  if ps = fail then return Concatenation("noseq:", ch.case); fi;
  C := ChainExtend(C0, c, r, ps, hom);
  if not IsHamQ(C, Size(Q), hom) then Error("C not Ham in Q"); fi;
  if Product(C.l) <> z then Error("voltage not z"); fi;
  if not IsHamLift(C, G) then Error("lift not Ham in G"); fi;
  return Concatenation("ok:", ch.case, ":r=", String(r));
end;
