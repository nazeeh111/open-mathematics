# Affine square-one-fibre scan, using the same descent as the adjacent model.
Read("one_edge_h_witnesses.g");;
if not IsBound(edgeFibreCap) then edgeFibreCap:=32768;; fi;
edgeAffineScan := function(group, fibreCap)
    local layer, pc, zero, norm, invtors, quotient, projection, find, tovec,
      toelt, q, x, a, rows, target, sol, defects, i, j, u, v, r, r4, key,
      squared, action, t, sum, pairs, tr, bottom, scanned;
    layer := LowerCentralSeriesOfGroup(group)[4];
    if not IsElementaryAbelian(layer) then
        Error("Expected the fourth lower-central term to be elementary abelian");
    fi;
    pc := Pcgs(layer);
    zero := List(pc,x->Zero(GF(2)));
    tovec := a->List(ExponentsOfPcElement(pc,a),x->x*One(GF(2)));
    toelt := v->PcElementByExponentsNC(pc,List(v,Int));
    projection := NaturalHomomorphismByNormalSubgroup(group,layer);
    quotient := Range(projection);
    bottom := AsSSortedList(quotient);
    invtors := [];
    for q in bottom do
        if q^2<>One(quotient) then continue; fi;
        x := PreImagesRepresentative(projection,q);
        rows := List(pc,a->tovec(a^x*a));
        target := tovec(x^-2);
        sol := SolutionMat(rows,target);
        if sol=fail then continue; fi;
        a := x*toelt(sol);
        if a^2<>One(group) then Error("Square-lift equation failed"); fi;
        Add(invtors,[q,a,NullspaceMat(rows)]);
    od;
    Print("One-edge admissibility scan: ",Length(invtors)," liftable fibres over order ",
          Size(quotient),", elementary layer rank ",Length(pc),"\n");
    # In bounded mode test only the first fibreCap first arguments.
    scanned := Minimum(Length(invtors), fibreCap);
    norm := [];
    action := [];
    defects := [];
    pairs := 0;
    for i in [1..scanned] do
        u := invtors[i];
        for j in [1..i] do
            v := invtors[j];
            pairs := pairs+1;
            r := u[2]*v[2];
            r4 := r^4;
            if r4<>One(group) then AddSet(defects,r4); fi;
            key := PositionSorted(bottom,u[1]*v[1]);
            if not IsBound(norm[key]) then
                squared := r^2;
                if ForAll(pc,a->a^squared=a) then
                    norm[key] := false;
                else
                    norm[key] := List(pc,a->tovec(a*a^r*a^squared*a^(squared*r)));
                    if ForAll(norm[key],a->a=zero) then norm[key] := false; fi;
                fi;
            fi;
            if norm[key]=false then continue; fi;
            if not IsBound(action[j]) then
                action[j] := List(pc,a->tovec(a^v[2]));
            fi;
            tr := norm[key];
            for t in u[3] do
                sum := (t*action[j])*tr;
                if sum<>zero then AddSet(defects,toelt(sum)); fi;
            od;
            for t in v[3] do
                sum := t*tr;
                if sum<>zero then AddSet(defects,toelt(sum)); fi;
            od;
        od;
    od;
    Print("Checked ",pairs," affine fibre pairs; ",Length(defects)," defect values\n");
    return rec(defects:=defects, complete:=scanned=Length(invtors));
end;;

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
