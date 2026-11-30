FirstCyclicProductFailure := function(g)
    local cyclic, i, j, h, c, joined, product;
    if IsAbelian(g) then
        return fail;
    fi;
    cyclic := Set(List(Difference(Elements(g), [One(g)]), Group));
    for i in [1 .. Length(cyclic)] do
        h := cyclic[i];
        for j in [i + 1 .. Length(cyclic)] do
            c := cyclic[j];
            joined := Size(ClosureGroup(h, c));
            product := Size(c) * Size(h) / Size(Intersection(c, h));
            if joined <> product then
                return [Size(h), Size(c), product, joined];
            fi;
        od;
    od;
    return fail;
end;;

ExportCayleyGroups := function(maxOrder, pathOrder)
    local n, i, g, witness, elements, table, automorphisms;
    for n in [2 .. maxOrder] do
        for i in [1 .. NumberSmallGroups(n)] do
            g := SmallGroup(n, i);
            witness := FirstCyclicProductFailure(g);
            if witness <> fail then
                table := [];
                automorphisms := [];
                if n <= pathOrder then
                    elements := Concatenation([One(g)], Difference(Elements(g), [One(g)]));
                    table := List(elements, x ->
                        List(elements, y -> Position(elements, x * y) - 1));
                    automorphisms := List(GeneratorsOfGroup(AutomorphismGroup(g)), a ->
                        List(elements, x -> Position(elements, Image(a, x)) - 1));
                fi;
                Print([n, i, witness, table, automorphisms], "\n");
            fi;
        od;
    od;
end;;
