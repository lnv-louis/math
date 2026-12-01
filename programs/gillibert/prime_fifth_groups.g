ImagePair := function(pair, a)
    return Set(List(pair, x -> Image(a, x)));
end;;

# One representative of (H, {c,c^-1}) per automorphism orbit.
ExportPrimeFifthGroups := function(p)
    local n, i, g, cl, a, elements, table, subgroups, orbit, h, b, pairs, c, rows;
    n := p^5;
    for i in [1 .. NumberSmallGroups(n)] do
        g := SmallGroup(n, i);
        cl := NilpotencyClassOfGroup(g);
        if cl < 3 then
            continue;
        fi;
        elements := Concatenation([One(g)], Difference(Elements(g), [One(g)]));
        table := List(elements, x -> List(elements, y -> Position(elements, x*y) - 1));
        a := AutomorphismGroup(g);
        subgroups := Filtered(AllSubgroups(g), h -> Size(h) in [p^2, p^3] and not IsNormal(g,h));
        rows := [];
        for orbit in OrbitsDomain(a, subgroups, function(h, a) return Image(a,h); end) do
            h := orbit[1];
            b := Stabilizer(a, h, function(h, a) return Image(a,h); end);
            pairs := Set(List(Filtered(elements, c -> Size(ClosureGroup(h,c)) = n),
                              c -> Set([c,c^-1])));
            for orbit in OrbitsDomain(b, pairs, ImagePair) do
                c := orbit[1][1];
                Add(rows, [SortedList(List(Elements(h), x -> Position(elements, x) - 1)),
                           Position(elements, c) - 1]);
            od;
        od;
        Print([i, cl, table, rows], "\n");
    od;
end;;
