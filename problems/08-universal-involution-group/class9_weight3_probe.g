# Analyse all weight-three leading terms against the four marked involutions.
C9GapSkipAffine := true;;
Read("class9_gap_probe.g");;

C9WeightThree := function()
    local group, series, id, pc3, pc4, next, pc7, epi8, model8, weight3, n3, n4,
        a, e, v, values, lifts, rows, target, vector, coset, origin, free, y,
        x, maybe, defect, tested, active, base, directions, candidate, shift,
        soluble, p, affine, k, b5, restricted, allDirections;
    group := C9GapGroup;
    series := C9GapSeries;
    id := C9GapId;
    pc3 := Pcgs(series[3]);
    pc4 := Pcgs(series[4]);
    n3 := LogInt(Size(series[3])/Size(series[4]),2);
    n4 := LogInt(Size(series[4])/Size(series[5]),2);
    next := pc4{[1..n4]};
    if not ForAll(pc3{[n3+1..Length(pc3)]},x->x in series[4]) or
       not ForAll(pc4{[n4+1..Length(pc4)]},x->x in series[5]) then
        Error("Expected a lower-central pc basis");
    fi;
    epi8 := NaturalHomomorphismByNormalSubgroup(group,series[8]);
    model8 := Range(epi8);
    pc7 := Pcgs(Image(epi8,series[7]));
    weight3 := [id];
    for a in pc3{[1..n3]} do
        Append(weight3,List(weight3,e->e*a));
    od;
    b5 := Pcgs(series[5]);
    b5 := b5{[1..LogInt(Size(series[5])/Size(series[7]),2)]};
    tested := 0;
    active := 0;
    for a in weight3 do
        if not a^2 in series[7] then continue; fi;
        rows := List(next,e->List(ExponentsOfPcElement(pc7,
            Image(epi8,Comm(e,a))),k->k*One(GF(2))));
        target := List(ExponentsOfPcElement(pc7,Image(epi8,a^-2)),k->k*One(GF(2)));
        vector := SolutionMat(rows,target);
        if vector=fail then continue; fi;
        coset := v->Product(List([1..n4],i->next[i]^Int(v[i])),id);
        origin := a*coset(vector);
        free := List(NullspaceMat(rows),coset);
        tested := tested+1;
        for y in C9GapMarks do
            maybe := Comm(origin,y)^2<>id or
                ForAny(free,e->Comm(origin*e,y)^2<>id);
            if not maybe then continue; fi;
            active := active+1;
            Print("Potential projected weight-three defects: ",active,
                "; remaining coset dimension ",Length(free),"\n");
            if Length(free)>14 then
                Print("Degree-four fibre exceeds fixed budget; unresolved.\n");
                return fail;
            fi;
            directions := [id];
            for e in free do Append(directions,List(directions,v->v*e)); od;
            for shift in directions do
                x := origin*shift;
                defect := Comm(x,y)^2;
                if defect=id then continue; fi;
                if not x^2 in series[8] then Error("Affine weight-seven equation failed"); fi;
                rows := List(b5,e->List(ExponentsOfPcElement(C9GapPc,e^x*e),k->k*One(GF(2))));
                target := List(ExponentsOfPcElement(C9GapPc,x^-2),k->k*One(GF(2)));
                vector := SolutionMat(rows,target);
                if vector=fail then continue; fi;
                candidate := x*Product(List([1..Length(b5)],i->b5[i]^Int(vector[i])),id);
                if candidate^2<>id or y^2<>id or (candidate*y)^4<>defect or
                   not defect in series[9] then Error("Failed explicit class-nine defect replay"); fi;
                Print("Verified nontrivial class-nine pair defect. Pc supports: ",
                    List([candidate,y],v->Positions(ExponentsOfPcElement(Pcgs(group),v),1)),"\n");
                Print("Defect coordinates in gamma9: ",ExponentsOfPcElement(Pcgs(series[9]),defect),"\n");
                return [candidate,y,defect];
            od;
        od;
    od;
    Print("Complete weight-three/mark pretest: ",tested," feasible leading terms; ",
          active," potentially defective projected supports. No liftable defect.\n");
    return false;
end;;
C9WeightThreeResult := C9WeightThree();;
