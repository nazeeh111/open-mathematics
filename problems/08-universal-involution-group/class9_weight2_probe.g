# Test both-inputs-in-gamma2 in the class-nine upper cover.
C9GapSkipAffine := true;;
Read("class9_gap_probe.g");;

C9WeightTwo := function()
    local g, s, id, pc2, pc3, n2, n3, e6, pc5, low, a, h,
        rows, target, solve, mk, base, dirs, families, left, right, x,
        y, defect, tests, pairs, possible, active;
    g := C9GapGroup;
    s := C9GapSeries;
    id := C9GapId;
    n2 := LogInt(Size(s[2])/Size(s[3]),2);
    n3 := LogInt(Size(s[3])/Size(s[4]),2);
    pc2 := Pcgs(s[2]);
    pc3 := Pcgs(s[3]);
    if [n2,n3]<>[6,8] or
       not ForAll(pc2{[n2+1..Length(pc2)]},a->a in s[3]) or
       not ForAll(pc3{[n3+1..Length(pc3)]},a->a in s[4]) then
        Error("Expected weight-two and weight-three pc coordinates");
    fi;
    pc2 := pc2{[1..n2]};
    pc3 := pc3{[1..n3]};
    e6 := NaturalHomomorphismByNormalSubgroup(g,s[6]);
    pc5 := Pcgs(Image(e6,s[5]));
    low := [id];
    for h in pc2 do Append(low,List(low,a->a*h)); od;

    families := [];
    for a in low do
        if not a^2 in s[5] then continue; fi;
        rows := List(pc3,h->List(ExponentsOfPcElement(pc5,Image(e6,Comm(h,a))),
            e->e*One(GF(2))));
        target := List(ExponentsOfPcElement(pc5,Image(e6,a^-2)),e->e*One(GF(2)));
        solve := SolutionMat(rows,target);
        if solve=fail then continue; fi;
        mk := v->Product(List([1..n3],i->pc3[i]^Int(v[i])),id);
        base := a*mk(solve);
        if not base^2 in s[6] then Error("Affine weight-five square failed"); fi;
        dirs := List(NullspaceMat(rows),mk);
        Add(families,[base,List(dirs,h->base*h)]);
    od;
    Print("Feasible weight-two families: ",Length(families),
        "; direction ranks ",List(families,f->Length(f[2])),"\n");

    tests := 0;
    pairs := 0;
    active := [];
    for left in [1..Length(families)] do
        x := families[left][1];
        for right in [left..Length(families)] do
            y := families[right][1];
            pairs := pairs+1;
            defect := Comm(x,y)^2;
            tests := tests+1;
            # If its degree-eight component is nonzero it is constant on
            # this family pair, so exact class eight forbids final lifts.
            if not defect in s[9] then
                Add(active,[left,right,"nonliftable in exact class eight"]);
                continue;
            fi;
            possible := defect<>id;
            for h in families[left][2] do
                tests := tests+1;
                defect := Comm(h,y)^2;
                if not defect in s[9] then Error("Degree-eight defect was not constant"); fi;
                if defect<>id then possible := true; fi;
            od;
            for h in families[right][2] do
                tests := tests+1;
                defect := Comm(x,h)^2;
                if not defect in s[9] then Error("Degree-eight defect was not constant"); fi;
                if defect<>id then possible := true; fi;
            od;
            if possible then
                Add(active,[left,right,"potential degree-nine defect"]);
            fi;
        od;
    od;
    Print("Family pairs and affine basis tests: ",pairs," ",tests,"\n");
    Print("Nonzero projected cases: ",active,"\n");
    return [families,active];
end;;

C9WeightTwoResult := C9WeightTwo();;
