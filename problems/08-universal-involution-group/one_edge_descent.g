# Affine square-one-fibre scan, using the same descent as the adjacent model.
Read("one_edge_h_witnesses.g");;
if not IsBound(edgeFibreCap) then edgeFibreCap:=32768;; fi;
Read("edge_affine_scan.g");;

# A specialized finite local calculation may reuse the cover and scan.
if not IsBound(edgeDefineOnly) or not edgeDefineOnly then
edgeDefectCut:=fail;;
edgeCandidate:=hFinal;;
edgeCandidateMarks:=hFinalMarks;;
for edgeIteration in [1..5] do
    edgeScan:=edgeAffineScan(edgeCandidate,edgeFibreCap);;
    if IsEmpty(edgeScan.defects) then
        Print("Completed all fibres: ",edgeScan.complete,"\n");
        break;
    fi;
    edgeDefectCut:=NaturalHomomorphismByNormalSubgroup(edgeCandidate,
        NormalClosure(edgeCandidate,Group(edgeScan.defects)));;
    edgeCandidate:=Range(edgeDefectCut);;
    edgeCandidateMarks:=List(edgeCandidateMarks,x->Image(edgeDefectCut,x));;
    edgeCheck(edgeCandidate,edgeCandidateMarks);
od;

if edgeFibreCap>=32768 and (not edgeScan.complete or not IsEmpty(edgeScan.defects)) then
    Error("Expected a complete defect-free final scan");
fi;
if edgeScan.complete and IsEmpty(edgeScan.defects) then
    edgeA:=edgeCandidateMarks[1];; edgeB:=edgeCandidateMarks[2];;
    edgeC:=edgeCandidateMarks[3];; edgeD:=edgeCandidateMarks[4];;
    edgeZ:=Comm(Comm(edgeA,edgeC),edgeB);;
    edgeWitnessValue:=Comm(Comm(edgeD,edgeZ),edgeD^(edgeC*edgeA));;
    if Size(edgeCandidate)<>2^53 or NilpotencyClassOfGroup(edgeCandidate)<>7 or
       not ForAll(edgeCandidateMarks,x->Order(x)=2) or
       Comm(edgeA,edgeB)<>One(edgeCandidate) or
       Size(Group(edgeA,edgeB,edgeC))<>64 or
       edgeWitnessValue=One(edgeCandidate) then
        Error("Unexpected one-edge exact finite admissible image");
    fi;
    Print("Exact one-edge maximal finite admissible image: order 2^53, class 7; ",
          "marked witness order ", Order(edgeWitnessValue),"\n");
fi;
fi;
