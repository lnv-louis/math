# Second run: other seed and groups for Theorem S; plus Corollary S2 (mixed quotients) inequalities:
#  (Sun)  pi_r(U) <= |T|/r ;  (V) every d_i (i in J) lies in Sh = Lambda*U ;
#  (S2)   W(Sh) <= sigma(m)/m * c_S * pi_r(U),  r = r0*m, S = primes(r0), c_S from mixed.log.
Read("ptlib.g");
UpDiv := function(hs, r) return Filtered(DivisorsInt(r), d -> ForAny(hs, h -> d mod h = 0)); end;
PiD := function(D, r) return Sum(D, g -> Phi(r / g), 0) / r; end;
Wt := function(S) return Sum(Set(S), d -> 1 / d, 0); end;
MTest := function(name, F0, C, r0, cS, steps, trials)
  local G, F, hom, Q, r, m, sig, Lam, t, parts, info, p, x, K, IJ, nu, T, U, Sh, bad, mx;
  G := DirectProduct(F0, C); F := Image(Embedding(G, 1));
  hom := NaturalHomomorphismByNormalSubgroup(G, F); Q := Image(hom); r := Size(Q);
  m := r / r0; sig := Sigma(m) / m;
  Lam := Filtered(Set(List(ConjugacyClassesSubgroups(F0), c -> Size(F0) / Size(Representative(c)))), d -> d > 1);
  bad := 0; mx := 0;
  for t in [1..trials] do
    parts := RandPart(G, F, hom, steps);
    info := [];
    for p in parts do
      x := p[1]; K := p[2];
      Add(info, rec(h := Index(G, ClosureGroup(K, F)), l := Index(F, Intersection(K, F)),
                    img := Set(List(Elements(Image(hom, K)), k -> Image(hom, x) * k))));
    od;
    IJ := Filtered(info, i -> i.l > 1);
    if IJ = [] then continue; fi;
    nu := Sum(IJ, i -> 1 / (i.h * i.l));
    T := Union(List(IJ, i -> i.img));
    U := UpDiv(List(IJ, i -> i.h), r);
    if PiD(U, r) > Length(T) / r then Print("SUN FAIL\n"); bad := bad + 1; fi;
    Sh := Set(Concatenation(List(Lam, l -> List(U, g -> l * g))));
    if ForAny(IJ, i -> not i.h * i.l in Sh) then Print("V FAIL\n"); bad := bad + 1; fi;
    if Wt(Sh) > sig * cS * PiD(U, r) then Print("S2 FAIL ", Wt(Sh), " ", sig * cS * PiD(U, r), "\n"); bad := bad + 1; fi;
    if Wt(Sh) / nu > mx then mx := Wt(Sh) / nu; fi;
  od;
  Print(name, " r=", r, " r0=", r0, " m=", m, " c_S=", cS, " sigma(m)/m*c_S=", sig * cS,
        " trials=", trials, " fails=", bad, " max W(Sh)/nu=", mx, " (", Float(mx), ")\n");
end;
Reset(GlobalMersenneTwister, 9274); Reset(GlobalRandomSource, 9274);
PTest("PSL(2,7)xC7", PSL(2,7), CyclicGroup(IsPermGroup, 7), [7,8], 1/4, 7/2, 6, 50);
PTest("PSL(2,7)xA4", PSL(2,7), AlternatingGroup(4), [7,8], 1/4, 7/2, 6, 50);
PTest("PSL(2,13)xC2", PSL(2,13), CyclicGroup(IsPermGroup, 2), [14,78,91], 8/91, 91/24, 6, 50);
PTest("PSL(2,8)xC2(seed2)", PSL(2,8), CyclicGroup(IsPermGroup, 2), [9,28], 1/7, 7/2, 6, 50);
MTest("PSL(2,8)xC5", PSL(2,8), CyclicGroup(IsPermGroup, 5), 1, 16/63, 6, 50);
MTest("PSL(2,8)xC10", PSL(2,8), CyclicGroup(IsPermGroup, 10), 2, 22/63, 6, 50);
MTest("PSL(2,7)xC5", PSL(2,7), CyclicGroup(IsPermGroup, 5), 1, 11/21, 6, 50);
MTest("PSL(2,7)xC10", PSL(2,7), CyclicGroup(IsPermGroup, 10), 2, 5/7, 6, 50);
MTest("PSL(2,7)xC15", PSL(2,7), CyclicGroup(IsPermGroup, 15), 3, 33/56, 6, 50);
MTest("PSL(2,13)xC5", PSL(2,13), CyclicGroup(IsPermGroup, 5), 1, 205/1092, 6, 40);
QUIT;
