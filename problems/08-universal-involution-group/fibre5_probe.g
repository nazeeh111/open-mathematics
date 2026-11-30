# Bounded search for actual involution pairs in the refined finite cover.
# These lifts need not lift to involutions of the universal group.
# Set G4FibreExhaustive:=true to exhaust the rank-13 gamma_5 spaces.
# gap -q -b -T -c 'Read("fibre5_probe.g"); ForceQuitGap(0);'
Read("pquot_refined_upper.g");;
G4FibreAmbient := G4Refined;;
G4FibreOne := One(G4FibreAmbient);;
G4FibreMarks := List(G4RefinedMarks,x->Image(G4RefinedEpi,x));;
G4FibreSeries := LowerCentralSeriesOfGroup(G4FibreAmbient);;
G4FibreW := G4FibreSeries[6];;
if not IsElementaryAbelian(G4FibreW) then Error("Expected W elementary abelian"); fi;
G4FibreWpc := Pcgs(G4FibreW);;
G4FibreZero := Zero(GF(2));;
G4FibreToVec := function(pc,element)
    local vec;
    vec := List(ExponentsOfPcElement(pc,element), e->e*One(GF(2)));
    ConvertToVectorRepNC(vec);
    return vec;
end;;
G4FibreFromVec := function(pc,vec)
    return PcElementByExponentsNC(pc,List(vec,Int));
end;;
G4FibreAction := function(pc,x)
    return List(pc,z->G4FibreToVec(pc,z^x*z));
end;;
G4FibreSolve := function(sem, target)
    local i,j,sol;
    sol := ListWithIdenticalEntries(Length(target),G4FibreZero);
    ConvertToVectorRepNC(sol);
    for i in [1..Length(target)] do
        j := sem.heads[i];
        if target[i]<>G4FibreZero and j<>0 then
            AddRowVector(target,sem.vectors[j]);
            AddRowVector(sol,sem.coeffs[j]);
        fi;
    od;
    if IsZero(target) then return sol; fi;
    return fail;
end;;

G4FibrePartners := ShallowCopy(G4FibreMarks);;
for G4FibreIndices in Combinations([1..4],3) do
    for G4FibreTemplate in [[1,2,1,2,3,1,2,1,3,2,3],
                            [1,2,3,1,2,1,3,1,3,2,3]] do
        G4FibreNew := Product(G4FibreMarks{G4FibreIndices{G4FibreTemplate}},G4FibreOne);
        if G4FibreNew^2<>G4FibreOne then Error("Partner is not square-one"); fi;
        if not G4FibreNew in G4FibrePartners then Add(G4FibrePartners,G4FibreNew); fi;
    od;
od;
G4FibreDefects := [];;
G4FibreFirst := fail;;
G4FibreSeed := 912317;;
if not IsBound(G4FibreExhaustive) then G4FibreExhaustive := false; fi;

G4FibreOffsets := function(dim, randoms, allPairs)
    local offsets,i,j,k,w;
    offsets := [[]];
    Append(offsets,List([1..dim],i->[i]));
    if allPairs then Append(offsets,Combinations([1..dim],2)); fi;
    for k in [1..randoms] do
        w := [];
        for i in [1..dim] do
            G4FibreSeed := (G4FibreSeed*48271) mod 2147483647;
            if G4FibreSeed mod 2=1 then Add(w,i); fi;
        od;
        Add(offsets,w);
    od;
    return Set(offsets);
end;;

# The square equation is linear modulo gamma_(2*weight). Products of
# two offsets contribute only in that discarded layer and squares of
# the offsets lie there. Eliminate the W directions to keep only
# offset vectors that can solve this first part of the square equation.
G4FibrePrefilter := function(weight,x,offsetBasis)
    local tail,proj,pc,rows,kernel,basis,zero,count;
    tail := G4FibreSeries[2*weight];
    proj := NaturalHomomorphismByNormalSubgroup(G4FibreW,tail);
    pc := Pcgs(Range(proj));
    rows := Concatenation(List(offsetBasis,p->G4FibreToVec(pc,Image(proj,(x*p)^2))),
        List(G4FibreWpc,w->G4FibreToVec(pc,Image(proj,w^x*w))));
    count := Length(offsetBasis);
    zero := List(offsetBasis,p->G4FibreZero);
    kernel := List(NullspaceMat(rows),v->v{[1..count]});
    Add(kernel,zero);
    basis := BasisVectors(Basis(VectorSpace(GF(2),kernel)));
    return List(basis,v->Product(offsetBasis{PositionsProperty(v,a->a<>G4FibreZero)},G4FibreOne));
end;;

G4FibreTest := function(weight, first, randoms, allPairs)
    local base, projection, quotient, lower, pc, x, maplow, lowImages,
          lowAction, offsets, setindices, p, a, solver, correction, lift,
          j, fourth, checks, success, failures;
    base := G4FibreSeries[weight];
    projection := NaturalHomomorphismByNormalSubgroup(G4FibreAmbient,G4FibreW);
    quotient := Range(projection);
    lower := Image(projection,base);
    if not IsElementaryAbelian(lower) then Error("Expected elementary lower fibres"); fi;
    x := G4FibrePartners[first];
    pc := Pcgs(lower);
    lowAction := G4FibreAction(pc,Image(projection,x));
    lowImages := List(NullspaceMat(lowAction),v->G4FibreFromVec(pc,v));
    maplow := List(lowImages,z->PreImagesRepresentative(projection,z));
    Print("Layer ",weight,", first index ",first,": quotient fixed rank ",Length(maplow),"\n");
    maplow := G4FibrePrefilter(weight,x,maplow);
    if (weight=5 and (Length(maplow)<=12 or
         (G4FibreExhaustive and Length(maplow)<=13))) or (weight=4 and Length(maplow)<=7) then
        offsets := Combinations([1..Length(maplow)]);
        Print("Exhaustive linear-prefilter offsets: ",Length(offsets),"\n");
    else
        offsets := G4FibreOffsets(Length(maplow),randoms,allPairs);
        Print("Sampled linear-prefilter offsets: ",Length(offsets)," over rank ",Length(maplow),"\n");
    fi;
    if weight=5 then
        solver := SemiEchelonMatTransformation(G4FibreAction(G4FibreWpc,x));
    fi;
    checks:=0; success:=0; failures:=0;
    for setindices in offsets do
        p := Product(maplow{setindices},G4FibreOne);
        a := x*p;
        if weight<>5 then
            solver := SemiEchelonMatTransformation(G4FibreAction(G4FibreWpc,a));
        fi;
        correction := G4FibreSolve(solver,G4FibreToVec(G4FibreWpc,a^-2));
        if correction=fail then continue; fi;
        lift := a*G4FibreFromVec(G4FibreWpc,correction);
        if lift^2<>G4FibreOne then Error("Proposed lift is not square-one"); fi;
        success:=success+1;
        for j in [1..Length(G4FibrePartners)] do
            checks:=checks+1;
            fourth := (lift*G4FibrePartners[j])^4;
            if fourth<>G4FibreOne then
                failures:=failures+1;
                AddSet(G4FibreDefects,fourth);
                if G4FibreFirst=fail then
                    G4FibreFirst := [weight,first,setindices,j,
                        PositionsProperty(correction,v->v<>G4FibreZero)];
                    Print("First genuine cover failure: ",G4FibreFirst,"\n");
                    Print("Fourth power order ",Order(fourth),
                          ", in gamma10: ",fourth in G4FibreSeries[10],"\n");
                fi;
            fi;
        od;
    od;
    Print("Liftable sampled fibres ",success,", pair checks ",checks,
          ", failures ",failures,"\n");
end;;

G4FibreTest(5,1,1000,true);
if IsEmpty(G4FibreDefects) then G4FibreTest(5,5,700,true); fi;
if IsEmpty(G4FibreDefects) then G4FibreTest(4,1,128,false); fi;
G4FibreNormal := NormalClosure(G4FibreAmbient,Subgroup(G4FibreAmbient,G4FibreDefects));;
Print("Observed defect normal closure: 2^",LogInt(Size(G4FibreNormal),2),
      "; conditional finite upper bound: 2^",
      LogInt(Size(G4FibreAmbient/G4FibreNormal),2),"\n");
