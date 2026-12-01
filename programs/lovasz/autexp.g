# usage: set N, IDS (list or "all") before reading. Reads ../perm<N>.txt, checks IdGroup,
# exports Aut generators as element-index permutations (0-based, perm-file order) to aut<N>.txt
D := "./";
inp := InputTextFile(Concatenation(D, "perm", String(N), ".txt"));
out := OutputTextFile(Concatenation(D, "aut", String(N), ".txt"), false);
SetPrintFormattingStatus(out, false);
line := ReadLine(inp); found := [];
while line <> fail do
  h := List(SplitString(Chomp(line), " "), Int);
  gid := h[2]; n := h[3];
  myelts := [];
  for k in [1..n] do
    t := List(SplitString(Chomp(ReadLine(inp)), " "), Int);
    Add(myelts, PermList(t + 1));
  od;
  Add(found, gid);
  if IDS = "all" or gid in IDS then
    PG := Group(myelts);
    if Size(PG) <> N or Length(Set(myelts)) <> N then Error("size"); fi;
    if IdGroup(PG) <> [N, gid] then Error("id ", gid); fi;
    srt := ShallowCopy(myelts); pos := [1..N]; SortParallel(srt, pos);
    A := AutomorphismGroup(PG);
    gens := GeneratorsOfGroup(A);
    AppendTo(out, "G ", gid, " ", N, " ", Size(A), " ", Length(gens), "\n");
    for a in gens do
      AppendTo(out, JoinStringsWithSeparator(List(myelts, x -> String(pos[PositionSorted(srt, Image(a, x))] - 1)), " "), "\n");
    od;
  fi;
  line := ReadLine(inp);
od;
CloseStream(out);
nonab := Filtered([1..NrSmallGroups(N)], i -> not IsAbelian(SmallGroup(N, i)));
Print("N=", N, " groups in file=", Length(found), " equal to nonabelian ids: ", found = nonab, "\n");
QUIT;
