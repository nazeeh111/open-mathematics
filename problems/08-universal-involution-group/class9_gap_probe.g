# Exact affine tests over gamma5 in the class-nine upper cover.
Read("pquot_refined_upper.g");;
Read("pquot_rank3_words.g");;
C9GapProjection := NaturalHomomorphismByNormalSubgroup(G4Refined,G4RefinedSeries[10]);;
C9GapGroup := Range(C9GapProjection);;
C9GapMarks := List(G4RefinedMarks,x->Image(C9GapProjection,Image(G4RefinedEpi,x)));;
C9GapSeries := LowerCentralSeriesOfGroup(C9GapGroup);;
C9GapLayer := C9GapSeries[5];;
C9GapId := One(C9GapGroup);;
C9GapPc := Pcgs(C9GapLayer);;
if not IsElementaryAbelian(C9GapLayer) then Error("Expected elementary gamma5 layer"); fi;
Print("Class-nine gamma5 rank: ",Length(C9GapPc),"\n");

C9GapValue := function(witnesses)
    local seen, x, y, images, null, r, r2, defect, possible, g, first,
          pc, checkCount, sourceWord;
    seen := [];
    first := fail;
    pc := Pcgs(C9GapGroup);
    checkCount := 0;
    for x in witnesses do
        if x[1]^2<>C9GapId then Error("Expected square-one input"); fi;
        images := List(C9GapPc,g->List(ExponentsOfPcElement(C9GapPc,g^x[1]*g),
            e->e*One(GF(2))));
        null := List(NullspaceMat(images),v->PcElementByExponentsNC(C9GapPc,List(v,Int)));
        for y in witnesses do
            if y[1]^2<>C9GapId then Error("Expected square-one input"); fi;
            checkCount := checkCount+1;
            r := x[1]*y[1];
            r2 := r^2;
            defect := r^4;
            possible := fail;
            if defect<>C9GapId then
                possible := x[1];
            elif ForAny(C9GapPc,g->g^r2<>g) then
                for g in null do
                    sourceWord := g^y[1];
                    sourceWord := sourceWord*(sourceWord^r);
                    if sourceWord*(sourceWord^r2)<>C9GapId then
                        possible := x[1]*g;
                        defect := (possible*y[1])^4;
                        break;
                    fi;
                od;
            fi;
            if possible<>fail then
                if possible^2<>C9GapId or defect=C9GapId or not defect in C9GapSeries[9] then
                    Error("Invalid affine class-nine defect");
                fi;
                if not defect in seen then
                    AddSet(seen,defect);
                    if first=fail then
                        first := [possible,y[1],defect];
                        Print("First defect after ",checkCount," ordered affine tests; seeds ",
                            x[2]," / ",y[2],"\n");
                        Print("Input pc supports: ",
                            List(first{[1,2]},g->Positions(ExponentsOfPcElement(pc,g),1)),
                            "\n");
                        Print("Degree-nine defect coordinates: ",
                            ExponentsOfPcElement(Pcgs(C9GapSeries[9]),defect),"\n");
                        return first;
                    fi;
                fi;
            fi;
        od;
    od;
    Print("No defects in ",checkCount," exact ordered gamma5-fibre tests.\n");
    return first;
end;;

if not IsBound(C9GapSkipAffine) then
C9GapSeed := List([1..4],i->[C9GapMarks[i],[i]]);;
C9GapResult := C9GapValue(C9GapSeed);;
if C9GapResult=fail then
    for C9GapTriple in Combinations([1..4],3) do
        for C9GapTemplate in G4Rank3Words do
            C9GapWord := C9GapTriple{C9GapTemplate};
            C9GapNew := Product(C9GapMarks{C9GapWord},C9GapId);
            if not C9GapNew in List(C9GapSeed,t->t[1]) then
                Add(C9GapSeed,[C9GapNew,C9GapWord]);
            fi;
        od;
    od;
    Print("Expanded validated word seeds: ",Length(C9GapSeed),"\n");
    C9GapResult := C9GapValue(C9GapSeed);
fi;
fi;
