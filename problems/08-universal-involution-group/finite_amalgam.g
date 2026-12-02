# Reconstruct and check the two admissible factors and their common marking.
Read("finite_amalgam_factors.g");;
Read("edge_affine_scan.g");;
faLoad := function(row)
    local g, m, scan;
    g := PcGroupCode(row[1],row[2]);
    m := List(row[3],r->PcElementByExponentsNC(Pcgs(g),r));
    if Size(Group(m))<>row[2] or not ForAll(m,x->x^2=One(g)) then
        Error("Invalid marking");
    fi;
    scan := edgeAffineScan(g,32768);
    if not scan.complete or not IsEmpty(scan.defects) then Error("Factor fails pair test"); fi;
    return [g,m];
end;;
faLeftModel := faLoad(FAData[1]);; faRightModel := faLoad(FAData[2]);;
faL := faLeftModel[1];; faR := faRightModel[1];;
faLM := faLeftModel[2];; faRM := faRightModel[2];;
# Left marking (Y,c,a,d), right marking (v,a,c,b); overlap marking (a,c,Y,v).
faLTuple := [faLM[3],faLM[2],faLM[1],Iterated(faLM{[1,4,3,4]},Comm)];;
faRTuple := [faRM[2],faRM[3],Iterated(faRM{[2,4,3]},Comm),faRM[1]];;
faOverlap := GroupHomomorphismByImages(Group(faLTuple),Group(faRTuple),faLTuple,faRTuple);;
faDefect := Iterated(faRM{[1,3,4,3]},Comm);;
if [Size(faL),Size(faR),Size(Group(faLTuple))]<>[2^31,2^17,128] or
   faOverlap=fail or not IsBijective(faOverlap) or Order(faDefect)<>2 or
   not ForAll(faRM,x->Comm(x,faDefect)=One(faR)) then
    Error("Unexpected intersection or obstruction");
fi;
Print("Admissible factors of orders 2^31 and 2^17, marked overlap order 128, ",
      "nonidentity central first defect on the right\n");
