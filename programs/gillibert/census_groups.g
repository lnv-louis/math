# Requires cayley_groups.g for FirstCyclicProductFailure.

# Print one line per non-Iwasawa SmallGroup of order lo..hi: its multiplication
# table, automorphism generators and maximal subgroups (identity is element 0).
ExportIrreducibleGroups := function(lo, hi)
    local n, i, g, elements, table, automorphisms, maxes, w;
    for n in [lo .. hi] do
        for i in [1 .. NumberSmallGroups(n)] do
            g := SmallGroup(n, i);
            w := FirstCyclicProductFailure(g);
            if w <> fail then
                elements := Concatenation([One(g)], Difference(Elements(g), [One(g)]));
                table := List(elements, x -> List(elements, y -> Position(elements, x * y) - 1));
                automorphisms := List(GeneratorsOfGroup(AutomorphismGroup(g)), a ->
                    List(elements, x -> Position(elements, Image(a, x)) - 1));
                maxes := List(Concatenation(List(ConjugacyClassesMaximalSubgroups(g), AsList)),
                    m -> List(Elements(m), x -> Position(elements, x) - 1));
                Print([n, i, w, table, automorphisms, maxes], "\n");
            fi;
        od;
    od;
end;;

# Print one line per non-regular minimal transitive group of degree n: its
# generators and its orbits on unordered pairs (points are 0-based).
ExportMinTrans := function(n)
    local i, G, classes, seen, v, orb;
    for i in [1 .. NrTransitiveGroups(n)] do
        G := TransitiveGroup(n, i);
        if Size(G) = n then continue; fi;
        if ForAny(MaximalSubgroupClassReps(G), M -> IsTransitive(M, [1 .. n])) then
            continue;
        fi;
        classes := [];
        seen := [];
        for v in [2 .. n] do
            if not v in seen then
                orb := Orbit(G, Set([1, v]), OnSets);
                Append(seen, List(Filtered(orb, e -> 1 in e), e -> Difference(e, [1])[1]));
                Add(classes, List(orb, e -> e - 1));
            fi;
        od;
        Print([n, i, Size(G), List(GeneratorsOfGroup(G), g -> List([1 .. n], x -> x ^ g - 1)),
            classes], "\n");
    od;
end;;
