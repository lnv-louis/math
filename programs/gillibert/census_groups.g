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

# As ExportMinTrans, but first discards groups with a proper transitive
# subgroup found cheaply: natural alternating or symmetric groups, an n-cycle,
# random two-generated subgroups (also with one generator of prime order),
# the derived subgroup, or Sylow subgroups
# and their normalizers. Every discard exhibits a proper transitive subgroup.
PrimeOrderElement := function(G)
    local x, o;
    x := PseudoRandom(G);
    o := Order(x);
    if o = 1 then return x; fi;
    return x ^ (o / Random(Set(Factors(o))));
end;;

IsProperTransitive := function(G, H, n)
    return Size(H) < Size(G) and IsTransitive(H, [1 .. n]);
end;;

HasCheapTransitiveSubgroup := function(G, n)
    local i, x, p, P;
    if n >= 5 and (IsNaturalSymmetricGroup(G) or IsNaturalAlternatingGroup(G)) then
        return true;
    fi;
    for i in [1 .. 200] do
        x := PseudoRandom(G);
        if Size(G) > n and CycleLengths(x, [1 .. n]) = [n] then
            return true;
        fi;
    od;
    for i in [1 .. 20] do
        if IsProperTransitive(G, Group(PseudoRandom(G), PseudoRandom(G)), n) then
            return true;
        fi;
    od;
    for i in [1 .. 100] do
        if IsProperTransitive(G, Group(PrimeOrderElement(G), PseudoRandom(G)), n) then
            return true;
        fi;
    od;
    if IsProperTransitive(G, DerivedSubgroup(G), n) then
        return true;
    fi;
    for p in Set(Factors(Size(G))) do
        P := SylowSubgroup(G, p);
        if IsProperTransitive(G, P, n) or IsProperTransitive(G, Normalizer(G, P), n) then
            return true;
        fi;
    od;
    return false;
end;;

# Groups larger than this bound skip the maximal subgroup test and are printed:
# the output is then a superset of the minimal transitive groups, which still
# yields every orbital graph, and large groups have few pair orbits.
MinTransCheckBound := 10^12;;

# ExportMinTransFast restricted to TransitiveGroup(n, i) with first <= i <= last.
ExportMinTransRange := function(n, first, last)
    local i, G, classes, seen, v, orb;
    for i in [first .. Minimum(last, NrTransitiveGroups(n))] do
        G := TransitiveGroup(n, i);
        if Size(G) = n or HasCheapTransitiveSubgroup(G, n) then continue; fi;
        if Size(G) <= MinTransCheckBound and
           ForAny(MaximalSubgroupClassReps(G), M -> IsTransitive(M, [1 .. n])) then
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

ExportMinTransFast := function(n)
    ExportMinTransRange(n, 1, NrTransitiveGroups(n));
end;;
