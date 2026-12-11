# Writes the multiplication table of every nonabelian group of order n to tables<n>/t<i>.txt
# (element 0 is the identity). Run: gap -q cayley_tables.g after setting n below.
n:=243;
for i in [1..NrSmallGroups(n)] do
  G:=SmallGroup(n,i);
  if IsAbelian(G) then continue; fi;
  el:=Concatenation([One(G)],Filtered(AsList(G),x->x<>One(G)));
  f:=OutputTextFile(Concatenation("tables",String(n),"/t",String(i),".txt"),false);
  SetPrintFormattingStatus(f,false);
  AppendTo(f,n,"\n");
  for a in el do
    AppendTo(f,JoinStringsWithSeparator(List(el,b->String(Position(el,a*b)-1))," "),"\n");
  od;
  CloseStream(f);
od;
QUIT;
