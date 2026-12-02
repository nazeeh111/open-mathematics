# Test the fourth-power law on all square-one lifts over an elementary fourth term.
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
