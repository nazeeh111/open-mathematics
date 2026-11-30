# Generate EdgeChartFile with `python3 one_edge_z2.py --charts`.
Read("matching_adjacent_admissibility.g");;
if not IsBound(EdgeChartFile) then Error("Set EdgeChartFile to the generated chart file"); fi;
Read(EdgeChartFile);;
if not IsEmpty(G4AdjDefects) or Size(G4AdjAdmissibleCandidate)<>2^18 then
    Error("Expected the exact adjacent model");
fi;
EdgeZ2 := function()
    local p,w,u,v,d,r,rotations,dihedral,labels,conjugates,cache,covered,
        updated,chart,mask,key,generated,position,added;
    p := G4AdjAdmissibleCandidate;
    w := G4AdjLiteralMarks[1];
    u := G4AdjLiteralMarks[2];
    v := G4AdjLiteralMarks[3];
    d := G4AdjLiteralMarks[4];
    r := u*v;
    rotations := [One(p),r,r^2,r^-1];
    dihedral := Concatenation(rotations,List(rotations,t->t*u));
    labels := Concatenation(dihedral,List(dihedral,t->w*t));
    conjugates := List(labels,t->d^t);
    if Length(Set(labels))<>16 or Length(Set(conjugates))<>16 then
        Error("Unexpected chart labeling");
    fi;
    cache := [];
    covered := Set(EdgeChartSeeds);
    repeat
        updated := ShallowCopy(covered);
        for chart in EdgeCharts do
            mask := Filtered([1..16],i->chart[i] in covered);
            key := 1+Sum(List(mask,i->2^(i-1)));
            if not IsBound(cache[key]) then
                generated := Subgroup(p,conjugates{mask});
                cache[key] := Filtered([1..16],i->conjugates[i] in generated);
            fi;
            for position in cache[key] do AddSet(updated,chart[position]); od;
        od;
        added := Length(updated)-Length(covered);
        covered := updated;
        Print("Chart closure points: ",Length(covered)," (+",added,")\n");
    until added=0;
    Print("Distinct chart masks checked: ",Number(cache),"\n");
    Print("Uncovered zero-based UT4 indices: ",List(Difference([1..64],covered),i->i-1),"\n");
end;;
EdgeZ2();
