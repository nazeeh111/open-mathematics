# Greedy class-ten quotients preserving a specified central involution.
Read("pquot_refined_upper.g");;
MonolithMarkers := List(G4RefinedMarks,x->Image(G4RefinedEpi,x));;
MonolithTop := Pcgs(G4RefinedSeries[10]);;

MonolithPrune := function(group, marks, target, trial)
    local omega, basis, kernel, projection, dropped, generator, bit, chain;
    dropped := [];
    chain := [];
    repeat
        omega := Omega(Centre(group),2);
        basis := [target];
        for generator in Pcgs(omega) do
            if not generator in Subgroup(group,basis) then
                Add(basis,generator);
            fi;
        od;
        if Length(basis)=1 then
            return [group,marks,target,dropped,chain];
        fi;
        if trial>1 then
            for bit in [2..Length(basis)] do
                if Random([0,1])=1 then
                    basis[bit] := basis[bit]*target;
                fi;
            od;
        fi;
        kernel := Subgroup(group,basis{[2..Length(basis)]});
        if target in kernel or not IsCentral(group,kernel) then
            Error("Invalid central complement");
        fi;
        Add(dropped,Length(basis)-1);
        projection := NaturalHomomorphismByNormalSubgroup(group,kernel);
        Add(chain,projection);
        target := Image(projection,target);
        marks := List(marks,marker->Image(projection,marker));
        group := Range(projection);
        if target=One(group) then Error("Lost the degree-ten target"); fi;
    until false;
end;;

MonolithTrial := function(i,trial)
    local records, group, marks, target, series, indices, j, elementary;
    records := MonolithPrune(G4Refined,MonolithMarkers,MonolithTop[i],trial);
    group := records[1];
    marks := records[2];
    target := records[3];
    series := LowerCentralSeriesOfGroup(group);
    if Length(series)<>11 or not target in series[10] then
        Error("Expected preserved class ten");
    fi;
    indices := List([1..10],j->LogInt(Size(series[j])/Size(series[j+1]),2));
    elementary := First([1..10],j->IsElementaryAbelian(series[j]));
    Print("Monolith ",i," trial ",trial,": order 2^",LogInt(Size(group),2),
          ", ranks ",indices,", centre 2^",LogInt(Size(Centre(group)),2),
          ", largest elementary lower term ",elementary,
          ", base 2^",LogInt(Size(group)/Size(series[elementary]),2),
          ", drops ",records[4],"\n");
    return records;
end;;

MonolithCandidates := [];;
if not IsBound(MonolithTrialCount) then MonolithTrialCount := 1; fi;
if not IsBound(MonolithIndices) then MonolithIndices := [1..Length(MonolithTop)]; fi;
for MonolithRound in [1..MonolithTrialCount] do
    for MonolithIndex in MonolithIndices do
        Add(MonolithCandidates,MonolithTrial(MonolithIndex,MonolithRound));
    od;
od;
