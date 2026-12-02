# Test of the modified Menon Prop 5.1 chain (attempt.md, Prop 5.1'), N = F_p = <p-elements>.
# Random coset partitions (indices may repeat). Checks, for the parts J with N not in H_i:
#  (a) N centralises G^(oo), N meets it in the centre;     (b) Lemma 4.2 class of l_i = [N : H_i cap N];
#  (c) |T| = r*nu;   (d) weak Sun in L = G/N for J and random subfamilies: kappa*r*dens(h) <= |union|;
#  (e) shell: dens{h_i*s} <= c*dens{h_i}, s in {p} u {q^ord_p(q)}, c = 1/p + (1-1/p) sum q^-ord;
#  (f) sum over distinct d_i of 1/d_i <= Pi*dens(shell).
Reset(GlobalMersenneTwister, 2746);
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
KAPPA := 7/8;
Chain := function(name, G, p, steps, trials)
  local F, N, hom, L, r, qs, sh, c, Pi, t, parts, info, pr, x, K, IJ, nu, T, dU, dK, dV, bad, mnS,
        sub, i, U, d, nJ, maxchain;
  F := DerivedSeriesOfGroup(G); F := F[Length(F)];
  N := NormalClosure(G, SylowSubgroup(G, p));
  bad := 0;
  if not IsSubset(Centralizer(G, F), N) then Print("N NOT CENTRALISING\n"); bad := bad + 1; fi;
  if not IsSubset(Centre(F), Intersection(N, F)) then Print("N CAP F NOT CENTRAL\n"); bad := bad + 1; fi;
  hom := NaturalHomomorphismByNormalSubgroup(G, N); L := Image(hom); r := Size(L);
  qs := Filtered(PrimeDivisors(Size(G)), q -> q <> p);
  sh := Concatenation([p], List(qs, q -> q^OrderMod(q, p)));
  c := 1/p + (1 - 1/p) * Sum(qs, q -> q^-OrderMod(q, p));
  Pi := Product(PrimeDivisors(Size(G)), q -> q / (q - 1));
  mnS := 10; nJ := 0; maxchain := 0;
  for t in [1..trials] do
    parts := RandPart(G, steps);
    if Sum(parts, pr -> Size(pr[2])) <> Size(G) then Print("NOT A PARTITION\n"); bad := bad + 1; fi;
    info := [];
    for pr in parts do
      x := pr[1]; K := pr[2];
      Add(info, rec(h := Index(G, ClosureGroup(K, N)), l := Index(N, Intersection(K, N)),
                    img := Set(List(Elements(Image(hom, K)), k -> Image(hom, x) * k))));
    od;
    IJ := Filtered(info, i -> i.l > 1);
    if IJ = [] then continue; fi;
    nJ := nJ + 1;
    if ForAny(IJ, i -> not ForAny(sh, s -> i.l mod s = 0)) then Print("CLASS FAIL\n"); bad := bad + 1; fi;
    nu := Sum(IJ, i -> 1 / (i.h * i.l));
    T := Union(List(IJ, i -> i.img));
    if Length(T) <> r * nu then Print("T FAIL\n"); bad := bad + 1; fi;
    for sub in Concatenation([IJ], List([1..6], k -> Filtered(IJ, i -> Random([0, 1]) = 1))) do
      if sub = [] then continue; fi;
      U := Union(List(sub, i -> i.img));
      d := Length(U) / (r * DensMult(List(sub, i -> i.h)));
      if d < mnS then mnS := d; fi;
      if d < KAPPA then Print("WEAK SUN FAIL\n"); bad := bad + 1; fi;
    od;
    dU := DensMult(List(IJ, i -> i.h));
    dK := DensMult(Concatenation(List(IJ, i -> List(sh, s -> i.h * s))));
    if dK > c * dU then Print("SHELL FAIL\n"); bad := bad + 1; fi;
    dV := Sum(Set(List(IJ, i -> i.h * i.l)), d -> 1 / d);
    if dV > Pi * dK then Print("V-IN-K FAIL\n"); bad := bad + 1; fi;
    if dV / nu > maxchain then maxchain := dV / nu; fi;
  od;
  Print(name, " |G|=", Size(G), " p=", p, " |N|=", Size(N), " r=|G/N|=", r, " trials=", trials,
        " with J<>[]: ", nJ, " fails=", bad, " min Sun ratio in G/N=", mnS,
        " max W(V)/nu=", Float(maxchain), " c*Pi/kappa=", Float(c * Pi / KAPPA), "\n");
end;
C := n -> CyclicGroup(IsPermGroup, n);
A5 := AlternatingGroup(5); S5 := SymmetricGroup(5);
SL25 := Image(IsomorphismPermGroup(SL(2,5)));
Chain("A5xC11", DirectProduct(A5, C(11)), 11, 12, 150);
Chain("S5xC11", DirectProduct(S5, C(11)), 11, 12, 120);
Chain("A5xC13", DirectProduct(A5, C(13)), 13, 12, 120);
Chain("A5x(C11:C5)", DirectProduct(A5, Image(IsomorphismPermGroup(SmallGroup(55, 1)))), 11, 12, 80);
Chain("SL(2,5)xC11", DirectProduct(SL25, C(11)), 11, 12, 80);
Chain("A5xC22", DirectProduct(A5, C(22)), 11, 12, 100);
Print("-- p = 7 (informational: c*Pi/kappa > 1, no claim) --\n");
Chain("A5xC7", DirectProduct(A5, C(7)), 7, 12, 120);
Chain("S5xC7", DirectProduct(S5, C(7)), 7, 12, 100);
Chain("A5x(C7:C3)", DirectProduct(A5, Image(IsomorphismPermGroup(SmallGroup(21, 1)))), 7, 12, 80);
Chain("A5xC14", DirectProduct(A5, C(14)), 7, 12, 100);
QUIT;
