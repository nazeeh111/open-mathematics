Read("mark_prefix_orbit.g");;
Read("pquot_refined_upper.g");;
if IsBound(EqualParityClassTen) and EqualParityClassTen then
    epEpi:=IdentityMapping(G4Refined);
else
    epEpi:=NaturalHomomorphismByNormalSubgroup(G4Refined,G4RefinedSeries[10]);
fi;
epG:=Range(epEpi);;
epSeries:=LowerCentralSeriesOfGroup(epG);;
for epI in [1..Length(epSeries)-1] do
    epTarget:=epSeries[Minimum(2*epI,Length(epSeries))];
    if not ForAll(Pcgs(epSeries[epI]),g->g^2 in epTarget) then
        Error("failed lower-central square containment");
    fi;
od;
epM:=List(G4RefinedMarks,x->Image(epEpi,Image(G4RefinedEpi,x)));;
epA:=epM[1];;
epQ35:=ModuloPcgs(epSeries[3],epSeries[5]);;
epQ46:=ModuloPcgs(epSeries[4],epSeries[6]);;
epSqRows:=List(epQ35,v->List(ExponentsOfPcElement(epQ46,Comm(v,epA)),n->n*One(GF(2))));;
if Length(epQ35)<>26 or Length(NullspaceMat(epSqRows))<>14 then Error("unexpected normalized square-kernel dimension"); fi;
epT:=List(mpSubsets,p->Product(epM{p},One(epG)));;
epRows:=List(mpGenerators,function(desc)
    local t,w;
    t:=Concatenation([epA^epT[desc[1]]],epM{desc[2]});
    w:=Product(t{desc[3]})^(epT[desc[4]]^-1);
    if w^2<>One(epG) then Error("translation generator not square-one"); fi;
    return epA*w;
end);;
epWords:=[One(epG)];;
for epV in epRows do Append(epWords,List(epWords,x->x*epV)); od;
epBad:=[];;
for epI in [1..Length(epT)] do
    epCount:=0;
    for epJ in [1..Length(epWords)] do
        epVal:=(epA*((epA*epWords[epJ])^epT[epI]))^4;
        if epVal<>One(epG) then
            if IsEmpty(epBad) then Print("First equal-parity defect: ",[epI,epJ],"\n"); fi;
            epCount:=epCount+1; AddSet(epBad,epVal);
        fi;
    od;
    Print("Equal parity correction ",mpSubsets[epI],": ",Length(epWords)," checks; ",epCount," defects\n");
od;
Print("Distinct equal-parity defects ",Length(epBad),"\n");
if not IsEmpty(epBad) then Error("nontrivial equal-parity defect"); fi;
