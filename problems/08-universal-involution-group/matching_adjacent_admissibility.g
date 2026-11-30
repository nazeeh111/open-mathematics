# Exact admissible descent in the finite adjacent upper cover.
# GAP + ANUPQ, from this directory:
# gap -q -b -T -K 768m -c 'Read("matching_adjacent_admissibility.g"); ForceQuitGap(0);'
Read("matching_adjacent_control.g");;

G4AdjScan := function(group)
    local layer, pc, zero, norm, invtors, quotient, projection, find, tovec,
      toelt, q, x, a, rows, target, sol, defects, i, j, u, v, r, r4, key,
      exponents, vectors, squared, action, t, sum, pairs, tr, bottom;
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
    Print("Adjacent admissibility scan: ",Length(invtors)," liftable fibres over order ",
          Size(quotient),", elementary layer rank ",Length(pc),"\n");
    norm := [];
    action := [];
    defects := [];
    pairs := 0;
    for i in [1..Length(invtors)] do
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
    return defects;
end;;

G4AdjAdmissibleCandidate := G4AdjFinal;;
G4AdjNew := fail;;
G4AdjLiteralMarks := List(G4AdjMarks,x->Image(
    NaturalHomomorphismByNormalSubgroup(G4AdjQ,G4AdjSecond),x));;
for G4AdjIteration in [1..6] do
    G4AdjDefects := G4AdjScan(G4AdjAdmissibleCandidate);
    if IsEmpty(G4AdjDefects) then
        Print("Exact adjacent group: order 2^",LogInt(Size(G4AdjAdmissibleCandidate),2),
              ", class ",NilpotencyClassOfGroup(G4AdjAdmissibleCandidate),"\n");
        break;
    fi;
    G4AdjFactor := NormalClosure(G4AdjAdmissibleCandidate,
        Subgroup(G4AdjAdmissibleCandidate,G4AdjDefects));
    G4AdjNew := NaturalHomomorphismByNormalSubgroup(G4AdjAdmissibleCandidate,G4AdjFactor);
    G4AdjLiteralMarks := List(G4AdjLiteralMarks,x->Image(G4AdjNew,x));
    G4AdjAdmissibleCandidate := Range(G4AdjNew);
    Print("Adjacent order after defect closure: 2^",
          LogInt(Size(G4AdjAdmissibleCandidate),2),"\n");
od;
if IsEmpty(G4AdjDefects) then
    G4AdjControlZ := G4AdjLiteralMarks[1];
    G4AdjControlD := G4AdjLiteralMarks[4];
    G4AdjControlR := G4AdjLiteralMarks[2]*G4AdjLiteralMarks[3];
    G4AdjExactSeries := LowerCentralSeriesOfGroup(G4AdjAdmissibleCandidate);
    Print("Exact adjacent lower central ranks: ",List([1..Length(G4AdjExactSeries)-1],i->
       LogInt(Size(G4AdjExactSeries[i])/Size(G4AdjExactSeries[i+1]),2)),"\n");
    for G4AdjControlT in [G4AdjControlR,G4AdjControlZ*G4AdjControlR] do
        G4AdjControlValue := Comm(Comm(G4AdjControlD,G4AdjControlZ),
                                   G4AdjControlD^G4AdjControlT);
        Print("Independent central marking witness order: ",Order(G4AdjControlValue),"\n");
    od;
fi;
