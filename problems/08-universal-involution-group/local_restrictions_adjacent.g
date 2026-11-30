# Ordinary exact adjacent-pattern subgroup checks in U'.
Read("matching_adjacent_admissibility.g");;
if not IsEmpty(G4AdjDefects) or Size(G4AdjAdmissibleCandidate)<>2^18 then
    Error("Expected exact admissible adjacent group");
fi;
Read("local_restrictions.g");;
lrNeighbors:=[];;
for lrX in [lrMarks[2],lrMarks[3],lrMarks[4]] do
    AddSet(lrNeighbors,lrA^lrX);
    AddSet(lrNeighbors,Comm(lrA,lrX));
od;
lrAdjTests:=0;; lrAdjMax:=0;; lrAdjFails:=[];; lrAdjBadGamma6:=[];;
for lrPair in Combinations(lrNeighbors,2) do
    for lrX in lrWitness do
        lrM:=Concatenation([lrA],lrPair,[lrX]);;
        if Length(Set(lrM))<>4 then continue; fi;
        if not ForAll(lrPair,x->Comm(lrA,x)=lrOne) then
            Error("A proof-certified adjacent pair failed in U'");
        fi;
        lrS:=Subgroup(G4Refined,lrM);;
        lrAdjMax:=Maximum(lrAdjMax,LogInt(Size(lrS),2));;
        lrAdjTests:=lrAdjTests+1;;
        lrLcs:=LowerCentralSeriesOfGroup(lrS);;
        if Length(lrLcs)>6 then Append(lrAdjBadGamma6,GeneratorsOfGroup(lrLcs[6])); fi;
        if GroupHomomorphismByImages(
            G4AdjAdmissibleCandidate,lrS,G4AdjLiteralMarks,lrM)=fail then
            Add(lrAdjFails,lrM);
        fi;
    od;
od;
Print("Adjacent-pattern tests ",lrAdjTests,"; maximum order 2^",lrAdjMax,
      "; marked-map failures ",Length(lrAdjFails),
      "; prohibited layer generator count ",Length(lrAdjBadGamma6),"\n");
