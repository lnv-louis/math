# Dump(name, G, normals, conj): subgroup classes, indices, containment of the given normal subgroups, and the
# compatibility relation comp(H,K) <=> |H||K| < |G||H cap K| (HK <> G). If conj = true, K is replaced by a random
# conjugate for every pair (second computation; HK = G is invariant under conjugation of H or K).
Dump := function(name, G, normals, conj)
  local cc, reps, n, idx, i, j, row, t, cont, N, K;
  t := Runtime();
  cc := ConjugacyClassesSubgroups(G);
  reps := List(cc, Representative);
  n := Length(reps);
  idx := List(reps, H -> Size(G) / Size(H));
  AppendTo(LOG, "G ", name, " size=", Size(G), " ncls=", n, " perfect_radical_size=", Size(PerfectResiduum(G)), "\n");
  AppendTo(LOG, "IDX ", idx, "\n");
  for N in normals do
    cont := List(reps, H -> IsSubset(H, N));
    AppendTo(LOG, "CONT ", Size(N), " ", JoinStringsWithSeparator(List(cont, function(x) if x then return "1"; else return "0"; fi; end), ""), "\n");
  od;
  for i in [1..n] do
    row := [];
    for j in [i+1..n] do
      K := reps[j];
      if conj then K := K ^ Random(G); fi;
      if Size(reps[i]) * Size(K) < Size(G) * Size(Intersection(reps[i], K)) then Add(row, 1);
      else Add(row, 0); fi;
    od;
    AppendTo(LOG, "R ", i, " ", JoinStringsWithSeparator(List(row, String), ""), "\n");
  od;
  AppendTo(LOG, "END ", name, " ms=", Runtime() - t, "\n");
end;
