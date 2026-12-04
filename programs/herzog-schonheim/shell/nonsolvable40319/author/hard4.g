SizeScreen([8192,24]);
# (40320, 40320#1), r = 1: G = F. Identify F and dump the compatibility relation.
LOG := "hard4.log";
PrintTo(LOG, "");
Read("dump.g");
F := PerfectGroup(IsPermGroup, 40320, 1);
ns := NormalSubgroups(F);
AppendTo(LOG, "ID40320#1 normal_sizes=", List(ns, Size), " ids=",
         List(Filtered(ns, N -> Size(N) in [120, 336]), IdGroup), " IdSL25=", IdGroup(SL(2,5)), " IdSL27=", IdGroup(SL(2,7)), "\n");
Dump("40320#1", F, [], false);
AppendTo(LOG, "DONE\n");
QUIT;
