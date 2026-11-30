# Replay the explicit defect in monolith 2 and test lifting its projection
# to the exact class-eight quotient.
MonolithIndices := [2];;
Read("monolith_probe.g");;

MonolithClassEightLift := function(data)
    local group, chain, pc, x, y, defect, target, lift, epi8, p8, series,
        a, leading, full, src, targetImages, k, k5, localProjection, q,
        representatives, change, corrections, z, trial, count;
    group := data[1];
    target := data[3];
    chain := data[5];
    pc := Pcgs(group);
    x := pc[18]*pc[20];
    y := pc[1];
    defect := (x*y)^4;
    if x^2<>One(group) or y^2<>One(group) or defect=One(group) or
       not target in NormalClosure(group,Subgroup(group,[defect])) then
        Error("Explicit defect failed verification");
    fi;
    Print("Verified exact defect at pc supports [18,20] and [1].\n");

    lift := x;
    for localProjection in Reversed(chain) do
        lift := PreImagesRepresentative(localProjection,lift);
    od;
    epi8 := NaturalHomomorphismByNormalSubgroup(G4Refined,G4RefinedSeries[9]);
    p8 := Range(epi8);
    if Size(p8)<>2^224 then Error("Expected exact class-eight order"); fi;
    a := Image(epi8,lift);
    series := LowerCentralSeriesOfGroup(p8);
    if Size(p8)/Size(series[4]) <>
       Size(group)/Size(LowerCentralSeriesOfGroup(group)[4]) then
        Error("Expected faithful projection through weight three");
    fi;
    leading := Maximum(Filtered([1..9],i->a^2 in series[i]));
    Print("Square of the selected class-eight lift is in lower-central term ",
          leading,".\n");
    if not a in series[3] then Error("Expected weight-three defect input"); fi;
    if leading=6 then
        Print("No class-eight square-one lift: all preimages differ by weight at least four, ",
              "which cannot change a nonzero weight-six square.\n");
        return false;
    fi;

    # The image in the class-eight quotient of ker(U' -> monolith)
    # is exactly the kernel of P8 -> monolith/gamma_9(monolith).
    src := GeneratorsOfGroup(G4Refined);
    targetImages := ShallowCopy(src);
    for localProjection in chain do
        targetImages := List(targetImages,g->Image(localProjection,g));
    od;
    full := GroupHomomorphismByImagesNC(G4Refined,group,src,targetImages);
    k := Image(epi8,Kernel(full));
    if not IsSubgroup(series[4],k) then Error("Expected kernel in weight four"); fi;
    k5 := Intersection(k,series[5]);
    localProjection := NaturalHomomorphismByNormalSubgroup(k,k5);
    q := Range(localProjection);
    if Size(q)>2^10 then Error("Unexpected large degree-four kernel"); fi;
    # In class eight, k5 has exponent two and commutes with weight four.
    # Its commutators with a are central, so their subgroup is the complete
    # set of corrections available once a degree-four coset is fixed.
    corrections := Subgroup(p8,List(GeneratorsOfGroup(k5),g->Comm(g,a)));
    representatives := AsSSortedList(q);
    count := 0;
    for z in representatives do
        change := PreImagesRepresentative(localProjection,z);
        trial := a*change;
        count := count+1;
        if trial^2 in corrections then
            Print("Square-one class-eight lift exists; degree-four cosets checked: ",count,".\n");
            return true;
        fi;
    od;
    Print("No square-one class-eight lift after all ",count," degree-four correction cosets.\n");
    return false;
end;;

MonolithClassEightLift(MonolithCandidates[1]);
