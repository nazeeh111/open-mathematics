# Compare replacements of q=[Y,d,a,d,c] to the H-orbit of q, H=<Y,c,a>.
if not IsBound(cfMarks) then Read("class_two_triple.g"); fi;
Read("first_obstruction_triples.g");;
emMarks := cfMarks{[1,2,3]};;
emD := cfMarks[4];;
emH := [One(cfQ)];;
for emX in emH do
    for emG in emMarks do
        if not emX*emG in emH then Add(emH,emX*emG); fi;
    od;
od;
if Length(emH)<>32 then Error("Expected a 32-element triple"); fi;
emQ := Iterated([emMarks[1],emD,emMarks[3],emD,emMarks[2]],Comm);;
emProducts := [One(cfQ)];;
for emI in [1..Length(emH)] do
    emX := emQ^emH[emI];
    if not emX in emProducts then
        if not ForAll(emProducts,e->Comm(emX,e)=One(cfQ)) then Error("Noncommuting orbit"); fi;
        Append(emProducts,List(ShallowCopy(emProducts),g->g*emX));
        Print("EB ",emI-1,"\n");
    fi;
od;

# Lift one representative of each square-one fibre modulo the elementary
# fourth term. Changing representatives cannot affect a weight-five word.
emLayer := LowerCentralSeriesOfGroup(cfQ)[4];;
emPC := Pcgs(emLayer);;
emProjection := NaturalHomomorphismByNormalSubgroup(cfQ,emLayer);;
emVector := g->ExponentsOfPcElement(emPC,g)*One(GF(2));;
emLifts := [emD];;
for emZ0 in Elements(Range(emProjection)) do
    if emZ0^2<>One(Range(emProjection)) then continue; fi;
    emX := PreImagesRepresentative(emProjection,emZ0);
    emRows := List(emPC,e->emVector(e^emX*e));
    emSolution := SolutionMat(emRows,emVector(emX^(-2)));
    if emSolution<>fail then
        emZ := emX*PcElementByExponentsNC(emPC,List(emSolution,Int));
        if emZ^2<>One(cfQ) then Error("Square-one lift failed"); fi;
        Add(emLifts,emZ);
    fi;
od;
if Length(emLifts)<>283 then Error("Expected 282 fibres plus the original marking"); fi;
for emTriple in endoCases do
    emValues := [];
    for emZ in emLifts do
        emW := Iterated([emH[emTriple[1]],emZ,emH[emTriple[2]],emZ,emH[emTriple[3]]],Comm);
        emPos := Position(emProducts,emW);
        if emPos<>fail and emPos>1 then AddSet(emValues,emPos-1); fi;
    od;
    for emPos in emValues do
        Print("EV ",emTriple[1]-1," ",emTriple[2]-1," ",emTriple[3]-1," ",emPos,"\n");
    od;
od;
Print("END_VARIANTS\n");

# Reuse this same universal class-two-triple group on the marking (v,a,c,b).
emLocalQ := Comm(cfMarks[1],cfMarks[3]);;
emLocal := Group(emLocalQ,cfMarks[2],cfMarks[3],cfMarks[4]);;
emAmbientV := Iterated(cfAmbientMarks{[1,2,3,4,1,4]},Comm);;
emAmbient := Group(Concatenation([emAmbientV],cfAmbientMarks{[1,2,3]}));;
if Size(emLocal)<>2^18 or Size(emAmbient)<>2^16 then Error("Unexpected enclosing subgroup sizes"); fi;
Print("Enclosing subgroup on v,a,b,c: image order 2^16, ordinary upper order 2^33\n");
