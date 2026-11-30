# Exact optimistic mixed-pair test in class nine, before final square conditions.
Read("class9_weight2_probe.g");;

C9Mixed := function()
    local g,s,id,pc3,pc4,xcoords,ycoords,pi6,pi8,pcY,pcX,yfamilies,
      marker, rows, null, element, low, family, a, points, h, x, sol,
      xbase, xfree, pair, y, v, tested, feasible, checks, active,
      defect, xi, yi, potential, ypoints, maxRank;
    g := C9GapGroup;
    s := C9GapSeries;
    id := C9GapId;
    pc3 := Pcgs(s[3]);
    pc4 := Pcgs(s[4]);
    if not ForAll(pc3,u->u^2 in s[6]) or
       not ForAll(pc4,u->u^2 in s[8]) then
        Error("Expected square bounds in weights three and four");
    fi;
    xcoords := pc4{[1..LogInt(Size(s[4])/Size(s[6]),2)]};
    ycoords := pc3{[1..LogInt(Size(s[3])/Size(s[5]),2)]};
    if Length(xcoords)<>42 or Length(ycoords)<>26 or
       not ForAll(pc3{[27..Length(pc3)]},u->u in s[5]) or
       not ForAll(pc4{[43..Length(pc4)]},u->u in s[6]) then
        Error("Expected lower-central pc coordinates");
    fi;
    pi6 := NaturalHomomorphismByNormalSubgroup(g,s[6]);
    pi8 := NaturalHomomorphismByNormalSubgroup(g,s[8]);
    pcY := Pcgs(Image(pi6,s[4]));
    pcX := Pcgs(Image(pi8,s[6]));
    element := function(basis, vector)
        return Product(List([1..Length(basis)],i->basis[i]^Int(vector[i])),id);
    end;

    yfamilies := [];
    for marker in C9GapMarks do
        rows := List(ycoords,h->List(ExponentsOfPcElement(pcY,
            Image(pi6,Comm(h,marker))),e->e*One(GF(2))));
        null := List(NullspaceMat(rows),v->element(ycoords,v));
        ypoints := List(null,h->marker*h);
        if not ForAll(ypoints,y->y^2 in s[6]) then Error("Invalid normalized y prefix"); fi;
        Add(yfamilies,[marker,ypoints]);
    od;
    Print("Normalized marker direction ranks: ",List(yfamilies,p->Length(p[2])),"\n");

    low := [];
    for family in C9WeightTwoResult[1] do
        a := family[1];
        points := [a];
        for h in family[2] do
            v := a^-1*h;
            Append(points,List(points,x->x*v));
        od;
        Append(low,points);
    od;
    Print("Possible weight-two/cubic prefixes: ",Length(low),"\n");

    tested := 0;
    feasible := 0;
    checks := 0;
    active := 0;
    maxRank := 0;
    for x in low do
        if x in s[3] then continue; fi;
        tested := tested+1;
        if not x^2 in s[6] then Error("Expected square through degree five"); fi;
        rows := List(xcoords,h->List(ExponentsOfPcElement(pcX,
            Image(pi8,Comm(h,x))),e->e*One(GF(2))));
        sol := SolutionMat(rows,List(ExponentsOfPcElement(pcX,Image(pi8,x^-2)),
                                    e->e*One(GF(2))));
        if sol=fail then continue; fi;
        xbase := x*element(xcoords,sol);
        xfree := List(NullspaceMat(rows),v->xbase*element(xcoords,v));
        if not xbase^2 in s[8] or not ForAll(xfree,z->z^2 in s[8]) then
            Error("Invalid square-through-seven family");
        fi;
        feasible := feasible+1;
        maxRank := Maximum(maxRank,Length(xfree));

        for pair in yfamilies do
            y := pair[1];
            potential := false;
            for xi in Concatenation([xbase],xfree) do
                checks := checks+1;
                defect := Comm(xi,y)^2;
                if defect<>id then potential := true; fi;
            od;
            for yi in pair[2] do
                checks := checks+1;
                defect := Comm(xbase,yi)^2;
                if defect<>id then potential := true; fi;
            od;
            if potential then
                active := active+1;
                if active<=8 then
                    Print("Potential mixed defect at feasible prefix ",feasible,
                          ", marker ",Position(C9GapMarks,y),
                          ", affine dimensions ",Length(xfree)," and ",Length(pair[2]),"\n");
                fi;
            fi;
        od;
    od;
    Print("Nonzero weight-two prefixes tested / feasible: ",tested," / ",feasible,"\n");
    Print("Maximum square-through-seven direction rank: ",maxRank,"\n");
    Print("Mixed affine basis evaluations / active family pairs: ",checks," / ",active,"\n");
    return active;
end;;

C9MixedResult := C9Mixed();;
