# Emit one (H, {c,c^-1}) per automorphism orbit of nonnormal deletions.
ExportOrder729 := function(first, last)
    local i, g, cl, phi, elts, colors, a, subgroups, h, hf, b, pairs, c, rows, table,
          subgroupAction, pairAction, model, iso, ordered;
    subgroupAction := function(h, a) return Image(a, h); end;
    pairAction := function(pair, a) return Set(List(pair, x -> Image(a, x))); end;
    for i in [first .. last] do
        g := SmallGroup(729, i);
        cl := NilpotencyClassOfGroup(g);
        if cl < 3 then continue; fi;
        phi := FrattiniSubgroup(g);
        elts := Elements(g);
        if elts[1] <> One(g) then Error("identity is not first"); fi;
        colors := Filtered(elts{[2..729]}, x -> x < x^-1);
        a := AutomorphismGroup(g);
        subgroups := Filtered(AllSubgroups(g), h -> Size(h) in [9, 27, 81]
            and not IsNormal(g, h) and Index(g, ClosureGroup(h, phi)) = 3);
        rows := [];
        for h in List(OrbitsDomain(a, subgroups, subgroupAction), Minimum) do
            hf := ClosureGroup(h, phi);
            b := Stabilizer(a, h, subgroupAction);
            model := SmallGroup(IdGroup(h));
            iso := IsomorphismGroups(model, h);
            ordered := List(Elements(model), x -> PositionSorted(elts, Image(iso, x)) - 1);
            if ordered[1] <> 0 then Error("identity is not first in subgroup"); fi;
            pairs := List(Filtered(colors, x -> not x in hf), x -> Set([x, x^-1]));
            for c in List(OrbitsDomain(b, pairs, pairAction), orbit -> Minimum(orbit)[1]) do
                Add(rows, [ordered, PositionSorted(elts, c) - 1]);
            od;
        od;
        Sort(rows);
        table := [];
        if not IsEmpty(rows) then
            table := List(elts, x -> List(elts, y -> PositionSorted(elts, x * y) - 1));
        fi;
        PrintTo("*stdout*", [i, cl, table, rows], "\n");
    od;
end;;
