ExportOrder64 := function()
    local i, g, elts, table, pairs, cls, h, colors, ordered, outside, a, hp,
          frattini, model, iso;
    for i in [1 .. NumberSmallGroups(64)] do
        g := SmallGroup(64, i);
        elts := Concatenation([One(g)], Difference(Elements(g), [One(g)]));
        table := List(elts, x -> List(elts, y -> Position(elts, x * y) - 1));
        colors := Filtered(elts{[2..64]}, x -> Position(elts, x) <= Position(elts, x^-1));
        frattini := FrattiniSubgroup(g);
        pairs := [];
        for cls in ConjugacyClassesSubgroups(g) do
            h := Representative(cls);
            if Size(cls) = 1 then continue; fi;
            hp := ClosureGroup(h, frattini);
            if Size(hp) <> 32 then continue; fi;
            outside := Filtered(colors, x -> not x in hp);
            model := SmallGroup(IdGroup(h));
            iso := IsomorphismGroups(model, h);
            ordered := Concatenation([One(model)], Difference(Elements(model), [One(model)]));
            Add(pairs, [List(ordered, a -> Position(elts, Image(iso, a))-1),
                        List(outside, a -> Position(elts, a)-1)]);
        od;
        PrintTo("*stdout*", [i, table, pairs], "\n");
    od;
end;;
SizeScreen([4096, 1000]);;
ExportOrder64();;
QUIT;
