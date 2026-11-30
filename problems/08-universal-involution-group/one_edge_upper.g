# Finite upper cover only. The pair law need not hold on spurious
# involutions of this cover.
Read("pquot_refined_upper.g");;
edgeMarks:=List(G4RefinedMarks,x->Image(G4RefinedEpi,x));;
edgeComm:=Comm(edgeMarks[1],edgeMarks[2]);;
edgeMap:=NaturalHomomorphismByNormalSubgroup(G4Refined,
    NormalClosure(G4Refined,Group(edgeComm)));;
edgeQ:=Range(edgeMap);;
edgeMarks:=List(edgeMarks,x->Image(edgeMap,x));;
edgeCheck:=function(q,m)
    local a,b,c,d,z,k,t,lc;
    a:=m[1]; b:=m[2]; c:=m[3]; d:=m[4];
    z:=Comm(Comm(a,c),b); k:=d*d^z;
    t:=Comm(k,d^(c*a));
    lc:=LowerCentralSeriesOfGroup(q);
    Print("One-edge cover size 2^",LogInt(Size(q),2),", class ",
        Length(lc)-1,"; marked test trivial: ",t=One(q),"\n");
    Print("Lower central ranks: ",List([1..Length(lc)-1],i->
        LogInt(Size(lc[i])/Size(lc[i+1]),2)), ", elementary fourth term: ",
        IsElementaryAbelian(lc[4]),"\n");
end;;
edgeCheck(edgeQ,edgeMarks);
# All witnesses below are square-one in the universal one-edge group.
# Start with marks, ab, the central triple involution, and d*d^z.
edgeA:=edgeMarks[1];; edgeB:=edgeMarks[2];;
edgeC:=edgeMarks[3];; edgeD:=edgeMarks[4];;
edgeZ:=Comm(Comm(edgeA,edgeC),edgeB);;
edgeWitness:=Set(Concatenation(edgeMarks,[edgeA*edgeB,edgeZ,edgeD*edgeD^edgeZ]));;
edgeRows:=[];;
edgeCut:=fail;;
for edgeRound in [0..2] do
    edgeCore:=ShallowCopy(edgeWitness);;
    for edgeX in edgeCore do
        AddSet(edgeRows,edgeX^2);
        for edgeY in edgeMarks do AddSet(edgeWitness,edgeX^edgeY); od;
    od;
    for edgePair in Combinations(edgeCore,2) do
        edgeX:=edgePair[1];; edgeY:=edgePair[2];;
        AddSet(edgeRows,(edgeX*edgeY)^4);
        if edgeRound<2 then AddSet(edgeWitness,(edgeX*edgeY)^2); fi;
    od;
    RemoveSet(edgeRows,One(edgeQ));
    Print("Round ",edgeRound," witnesses ",Length(edgeCore),
          ", accumulated nontrivial relations ",Length(edgeRows),"\n");
    if Length(edgeRows)>0 then
        edgeCut:=NaturalHomomorphismByNormalSubgroup(edgeQ,
            NormalClosure(edgeQ,Group(edgeRows)));;
        edgeFinal:=Range(edgeCut);;
        edgeFinalMarks:=List(edgeMarks,x->Image(edgeCut,x));;
        edgeCheck(edgeFinal,edgeFinalMarks);
    fi;
od;
