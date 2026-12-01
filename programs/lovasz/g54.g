D := "./";
inp := InputTextFile(Concatenation(D, "perm162.txt"));
line := ReadLine(inp);
while line <> fail do
  h := List(SplitString(Chomp(line), " "), Int);
  myelts := List([1..h[3]], k -> PermList(List(SplitString(Chomp(ReadLine(inp)), " "), Int) + 1));
  if h[2] = 54 then break; fi;
  line := ReadLine(inp);
od;
ainp := InputTextFile(Concatenation(D, "aut162.txt"));
line := ReadLine(ainp);
while line <> fail do
  h := List(SplitString(Chomp(line), " "), Int);
  ag := List([1..h[5]], k -> PermList(List(SplitString(Chomp(ReadLine(ainp)), " "), Int) + 1));
  if h[2] = 54 then break; fi;
  line := ReadLine(ainp);
od;
A := Group(ag); Print("|A|=", Size(A), "\n");
PG := Group(myelts);
Print("involutions=", Number(myelts, x -> Order(x) = 2), " StructureDescription=", StructureDescription(PG), "\n");
reps := [[1,2,3,4,5],[1,2,3,4,9],[1,2,3,8,9],[1,2,7,8,9],[1,6,7,8,9]];
tot := 0;
for r in reps do
  S := Set(Concatenation(List(r, k -> [k+1, Position(myelts, myelts[k+1]^-1)])));
  o := Size(A) / Size(Stabilizer(A, S, OnSets));
  tot := tot + o;
  Print(r, " inv=", Number(r, k -> Order(myelts[k+1]) = 2), " orbit=", o, "\n");
od;
Print("sum=", tot, "\n");
QUIT;
