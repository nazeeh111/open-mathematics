# Enumerate possible kernels on <q,a,c,b> using both exact local bounds.
Read("matching_adjacent_admissibility.g");;
omA := G4AdjAdmissibleCandidate;;
omMarks := G4AdjLiteralMarks;;
omF := Group(omMarks{[2,3,4]});;
omE := NormalClosure(omA,Group(omMarks[1]));;
omQ := Iterated(G4AdjImage{[1,2,3,4,1,4,3]},Comm);;
omImageMarks := Concatenation([omQ],G4AdjImage{[1,3,2]});;
omImage := Group(omImageMarks);;
omMap := GroupHomomorphismByImages(omA,omImage,omMarks,omImageMarks);;
if omMap=fail or not IsSurjective(omMap) then Error("Local marking map failed"); fi;
omK := Kernel(omMap);;
if Size(omF)<>2048 or Size(omE)<>128 or not IsElementaryAbelian(omE) or
   Size(omK)<>32 or not IsSubgroup(omE,omK) then Error("Unexpected local module"); fi;
omW := Comm(Comm(omMarks[1],omMarks[4]),omMarks[3]);;
if not omW in omK or omW=One(omA) then Error("Unexpected defect"); fi;
omSpaces := Filtered(AllSubgroups(omK), h->ForAll(GeneratorsOfGroup(omF),g->h^g=h));;
omCounts := List([2..7],r->[r,Number(omSpaces,h->Index(omE,h)=2^r and omW in h),
                             Number(omSpaces,h->Index(omE,h)=2^r and not omW in h)]);;
Print("Module dimension, candidate kernels killing or preserving the first defect: ",omCounts,"\n");
omPC := Pcgs(omE);;
omTails := function(x,s)
    local j,coeff;
    coeff:=ExponentsOfPcElement(omPC,x);
    Print("ORBIT_TERM ",s," ",Sum([1..Length(coeff)],i->2^(i-1)*coeff[i]),"\n");
    if Length(s)<11 then
        for j in [1..3] do
            omTails(Comm(x,omMarks[[2,4,3][j]]),Concatenation(s,String(j-1)));
        od;
    fi;
end;;
omTails(omMarks[1],"0123032");
if omCounts<>[[2,1,0],[3,1,2],[4,1,4],[5,0,3],[6,0,3],[7,0,1]] then
    Error("Unexpected invariant kernel enumeration");
fi;
