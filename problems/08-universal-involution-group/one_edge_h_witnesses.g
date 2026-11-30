# Refine the one-edge cover with true square-one witnesses from the marked H.
Read("one_edge_upper.g");;
hA:=edgeFinalMarks[1];; hB:=edgeFinalMarks[2];; hC:=edgeFinalMarks[3];;
hD:=edgeFinalMarks[4];; hH:=Group(hA,hB,hC);;
if Size(hH)<>64 then Error("Unexpected image size for the exact UT4 triple"); fi;
hAll:=AsSSortedList(hH);;
hBase:=Filtered(hAll,x->x^2=One(hH));;
hOrbit:=Set(List(hAll,h->hD^h));;
hBaseWitness:=Union(hBase,hOrbit);;
hWitness:=ShallowCopy(hBaseWitness);;
for hPair in Combinations(hBaseWitness,2) do
    AddSet(hWitness,(hPair[1]*hPair[2])^2);
od;
Print("UT4 involutions incl identity ",Length(hBase),", d orbit ",Length(hOrbit),
      ", total one-step witnesses ",Length(hWitness),"\n");
hRows:=[];;
for hPair in Combinations(hWitness,2) do
    hValue:=(hPair[1]*hPair[2])^4;
    if hValue<>One(edgeFinal) then AddSet(hRows,hValue); fi;
od;
Print("Nonzero UT4 witness relators ",Length(hRows),"\n");
hCut:=NaturalHomomorphismByNormalSubgroup(edgeFinal,NormalClosure(edgeFinal,Group(hRows)));;
hFinal:=Range(hCut);;
hFinalMarks:=List(edgeFinalMarks,x->Image(hCut,x));;
edgeCheck(hFinal,hFinalMarks);
