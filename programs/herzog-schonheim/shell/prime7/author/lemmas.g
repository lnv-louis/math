# Tests for PRIME7.md (GAP 4). N = F_7 = <7-elements>, Q = G/N, Fb = image of G^(oo) in Q.
# Part 1: explicit witness (A5 x C7): a coset partition (indices repeat) whose non-universal
#         parts J have image T in Q = A5 with |T| = 7 < 60*dens(heads) = 8 (Sun fails for J).
# Part 2: random coset partitions (indices may repeat). Checks, per partition:
#  (1) Lemma 4.2: every l_i > 1 is divisible by 7, 8, 3^6 or 5^6;
#  (2) Lemma CAP: universal images pairwise disjoint, disjoint from T, gcd(h_u, h_i) > 1 for i in J;
#  (3) Lemma AS/LOC: per Fb-coset y, deficit_y = |Fb|*dens(a_i : i in J meets y) - |T cap y|;
#      deficit_y <= delta(Fb) and deficit_y > 0 only if no part of J meeting y has a_i = 1;
#      global |T| >= r*dens(h_i) - sum_y deficit_y;
#  (4) Menon Lemma 6.1 on every N-fibre; (5) Omega7 cap Omega8 empty;
#  (6) Lemma SPLIT: a part with l = 7 or 8 has K cap M = (K cap F)(K cap N), M = F N.
Reset(GlobalMersenneTwister, 2771);
DensMult := function(X)
  local L;
  X := Set(X); L := Lcm(X);
  return Sum(Filtered(DivisorsInt(L), d -> ForAny(X, x -> d mod x = 0)), d -> Phi(L / d)) / L;
end;
RandPart := function(G, steps)
  local parts, i, j, x, H, K, T;
  parts := [[One(G), G]];
  for i in [1..steps] do
    j := Random([1..Length(parts)]);
    x := parts[j][1]; H := parts[j][2];
    if Size(H) = 1 then continue; fi;
    K := Random(MaximalSubgroups(H));
    if Random([1..3]) = 1 and Size(K) > 1 then K := Random(MaximalSubgroups(K)); fi;
    T := RightTransversal(H, K);
    Remove(parts, j);
    Append(parts, List(T, t -> [x * t^-1, K]));
  od;
  return parts;
end;

Info7 := function(G, parts)
  local F, N, M, hom, Q, Fb, r, info, pr, x, K, Kb;
  F := DerivedSeriesOfGroup(G); F := F[Length(F)];
  N := NormalClosure(G, SylowSubgroup(G, 7)); M := ClosureGroup(F, N);
  hom := NaturalHomomorphismByNormalSubgroup(G, N); Q := Image(hom); Fb := Image(hom, M);
  info := [];
  for pr in parts do
    x := pr[1]; K := pr[2]; Kb := Image(hom, K);
    Add(info, rec(h := Index(G, ClosureGroup(K, N)), l := Index(N, Intersection(K, N)),
      a := Index(Fb, Intersection(Kb, Fb)), K := K, x := x,
      split := Size(Intersection(K, M)) = Size(Intersection(K, F)) * Size(Intersection(K, N)),
      img := Set(List(Elements(Kb), k -> Image(hom, x) * k))));
  od;
  return rec(F := F, N := N, M := M, hom := hom, Q := Q, Fb := Fb, r := Size(Q), info := info);
end;

# ---------- Part 1: witness ----------
A5 := AlternatingGroup(5);
pair := First(Cartesian(Filtered(Elements(A5), g -> Order(g) = 3), Filtered(Elements(A5), g -> Order(g) = 2)),
              p -> Order(p[1] * p[2]) = 5);
G := DirectProduct(A5, CyclicGroup(IsPermGroup, 7));
e1 := Embedding(G, 1); e2 := Embedding(G, 2); c := Image(e2, GeneratorsOfGroup(CyclicGroup(IsPermGroup, 7))[1]);
a := Image(e1, pair[1]); b := Image(e1, pair[2]);
parts := [[One(G), Group(a)], [a * c, Group(b)], [c^2, Group(a * b)]];
covered := Union(List(parts, p -> List(Elements(p[2]), k -> p[1] * k)));
Tpts := Set(List(covered, g -> Image(Projection(G, 1), g)));
for g in Elements(G) do
  if g in covered then continue; fi;
  if Image(Projection(G, 1), g) in Tpts then Add(parts, [g, TrivialSubgroup(G)]);
  else
    if ForAll(parts, p -> not g in List(Elements(p[2]), k -> p[1] * k)) then
      Add(parts, [g, Image(e2)]); covered := Union(covered, List(Elements(Image(e2)), k -> g * k));
    fi;
  fi;
od;
I := Info7(G, parts);
J := Filtered(I.info, i -> i.l > 1);
T := Union(List(J, i -> i.img));
Print("Witness A5xC7: partition=", Sum(parts, p -> Size(p[2])) = Size(G) and
      Size(Union(List(parts, p -> List(Elements(p[2]), k -> p[1] * k)))) = Size(G),
      " parts=", Length(parts), " |T|=", Length(T), " r*dens(J heads)=", I.r * DensMult(List(J, i -> i.h)),
      " J heads=", Set(List(J, i -> i.h)), " distinct indices=", Length(Set(List(I.info, i -> i.h * i.l))) = Length(parts), "\n");

# ---------- Part 2: random partitions ----------
TestP7 := function(name, G, delta, steps, trials)
  local t, I, J, Un, T, bad, ndef, fib, y, Jy, dy, totdef, i, j, u, nfib, Om7, Om8, pts, pr, nJ;
  bad := 0; ndef := 0; nfib := 0; nJ := 0;
  for t in [1..trials] do
    I := Info7(G, RandPart(G, steps));
    J := Filtered(I.info, i -> i.l > 1); Un := Filtered(I.info, i -> i.l = 1);
    if J = [] then continue; fi;
    nJ := nJ + 1;
    if ForAny(J, i -> not ForAny([7, 8, 729, 15625], s -> i.l mod s = 0)) then Print("CLASS FAIL\n"); bad := bad + 1; fi;
    T := Union(List(J, i -> i.img));
    for i in [1..Length(Un)] do
      if Intersection(Un[i].img, T) <> [] then Print("CAP: univ meets T\n"); bad := bad + 1; fi;
      if ForAny(J, j -> Gcd(Un[i].h, j.h) = 1) then Print("CAP: coprime head\n"); bad := bad + 1; fi;
      for j in [i+1..Length(Un)] do
        if Intersection(Un[i].img, Un[j].img) <> [] then Print("CAP: univ overlap\n"); bad := bad + 1; fi;
      od;
    od;
    totdef := 0;
    for fib in RightCosets(I.Q, I.Fb) do
      pts := Set(Elements(fib)); nfib := nfib + 1;
      Jy := Filtered(J, i -> Intersection(i.img, pts) <> []);
      if Jy = [] then continue; fi;
      dy := Size(I.Fb) * DensMult(List(Jy, i -> i.a)) - Length(Intersection(T, pts));
      if dy > 0 then
        ndef := ndef + 1; totdef := totdef + dy;
        if dy > delta then Print("AS: deficit > delta\n"); bad := bad + 1; fi;
        if ForAny(Jy, i -> i.a = 1) then Print("LOC: deficit with pure part\n"); bad := bad + 1; fi;
      fi;
    od;
    if Length(T) < I.r * DensMult(List(J, i -> i.h)) - totdef then Print("AS: global fail\n"); bad := bad + 1; fi;
    for i in [1..Length(J)] do
      for j in [i+1..Length(J)] do
        if Intersection(J[i].img, J[j].img) <> [] then
          if Gcd(J[i].l, J[j].l) = 1 then Print("6.1 coprime\n"); bad := bad + 1; fi;
          if (J[i].l = 7 and J[j].l mod 7 <> 0) or (J[j].l = 7 and J[i].l mod 7 <> 0) then Print("6.1 seven\n"); bad := bad + 1; fi;
          if (J[i].l = 8 and J[j].l mod 7 <> 0 and J[j].l mod 8 <> 0) or
             (J[j].l = 8 and J[i].l mod 7 <> 0 and J[i].l mod 8 <> 0) then Print("6.1 eight\n"); bad := bad + 1; fi;
        fi;
      od;
    od;
    Om7 := Union(List(Filtered(J, i -> i.l = 7), i -> i.img));
    Om8 := Union(List(Filtered(J, i -> i.l = 8), i -> i.img));
    if Intersection(Om7, Om8) <> [] then Print("Omega overlap\n"); bad := bad + 1; fi;
    if ForAny(J, i -> (i.l = 7 or i.l = 8) and not i.split) then Print("SPLIT FAIL\n"); bad := bad + 1; fi;
  od;
  Print(name, " |G|=", Size(G), " r=", Size(I.Q), " |Fb|=", Size(I.Fb), " trials=", trials, " with J: ", nJ,
        " fibres=", nfib, " deficit fibres=", ndef, " fails=", bad, "\n");
end;
C := n -> CyclicGroup(IsPermGroup, n);
S5 := SymmetricGroup(5);
SL25 := Image(IsomorphismPermGroup(SL(2,5)));
F21 := Image(IsomorphismPermGroup(SmallGroup(21, 1)));
F56 := Image(IsomorphismPermGroup(SmallGroup(56, 11)));
Print("SmallGroup(56,11) = ", StructureDescription(F56), "\n");
TestP7("A5xC7", DirectProduct(A5, C(7)), 1, 14, 150);
TestP7("S5xC7", DirectProduct(S5, C(7)), 1, 14, 100);
TestP7("A5x(C7:C3)", DirectProduct(A5, F21), 1, 14, 80);
TestP7("A5xC28", DirectProduct(A5, C(28)), 1, 14, 80);
TestP7("SL(2,5)xC7", DirectProduct(SL25, C(7)), 2, 14, 80);
TestP7("A5x(C2^3:C7)", DirectProduct(A5, F56), 1, 14, 60);
QUIT;
