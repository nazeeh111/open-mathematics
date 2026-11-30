# Nonzero-parity pairs in class nine, with exact squares through degree seven.
C9GapSkipAffine := true;;
Read("class9_gap_probe.g");;

C9Marked := function()
    local g,s,id,pi8,pc5,pc8,n8,pc3,pc4,xcoords,cubes,a,m,h,sol,element,
        normal,make,conjs,left,right,other,base,diff,originVec,mod8,remaining,
        allchecks,blocked,unresolved,kind,dimMax,pairCount;
    g := C9GapGroup; s := C9GapSeries; id := C9GapId;
    pi8 := NaturalHomomorphismByNormalSubgroup(g,s[8]);
    pc5 := Pcgs(Image(pi8,s[5]));
    pc8 := Pcgs(s[8]);
    n8 := LogInt(Size(s[8])/Size(s[9]),2);
    pc3 := Pcgs(s[3]);
    pc4 := Pcgs(s[4]);
    if not ForAll(pc3,u->u^2 in s[6]) or not ForAll(pc4,u->u^2 in s[8]) then
        Error("Expected square bounds");
    fi;
    xcoords := pc4{[1..86]};
    if not ForAll(pc3{[9..Length(pc3)]},u->u in s[4]) or
       not ForAll(pc4{[87..Length(pc4)]},u->u in s[7]) then
        Error("Expected lower-central pc coordinates");
    fi;
    element := vector->Product(List([1..86],i->xcoords[i]^Int(vector[i])),id);
    cubes := [id];
    for a in pc3{[1..8]} do Append(cubes,List(cubes,b->b*a)); od;

    make := function(m)
        local rows0, rows, h, k, a, x, r, sol, null, origin, dirs, seeds;
        rows0 := List(xcoords,h->Image(pi8,Comm(h,m)));
        seeds := [];
        for a in cubes do
            x := m*a;
            r := x^2;
            if not r in s[5] then continue; fi;
            rows := List([1..86],function(k)
                local t;
                t := rows0[k];
                if k<=18 then t := t*Image(pi8,Comm(xcoords[k],a)); fi;
                return List(ExponentsOfPcElement(pc5,t),e->e*One(GF(2)));
            end);
            sol := SolutionMat(rows,List(ExponentsOfPcElement(pc5,Image(pi8,r^-1)),
                                        e->e*One(GF(2))));
            if sol=fail then continue; fi;
            origin := x*element(sol);
            null := List(NullspaceMat(rows),element);
            dirs := List(null,t->origin*t);
            if not origin^2 in s[8] or not ForAll(dirs,h->h^2 in s[8]) then
                Error("Invalid square-through-seven family");
            fi;
            Add(seeds,[origin,dirs]);
        od;
        return seeds;
    end;
    normal := List(C9GapMarks{[1,2]},make);
    Print("Cubic slices and high-direction ranks: ",
          List(normal,seeds->[Length(seeds),Set(List(seeds,p->Length(p[2])))]),"\n");

    allchecks := 0;
    blocked := 0;
    unresolved := 0;
    dimMax := 0;
    pairCount := 0;
    for kind in [1,2] do
        # For distinct parities the previously verified IA automorphisms
        # normalize both quadratic components independently. With the same
        # parity the relative quadratic part is retained.
        conjs := [id];
        if kind=1 then
            for m in C9GapMarks{[2,3,4]} do Append(conjs,List(conjs,h->h*m)); od;
        fi;
        for left in normal[1] do
            for other in normal[kind] do
                for h in conjs do
                    right := [other[1]^h,List(other[2],t->t^h)];
                    pairCount := pairCount+1;
                    base := Comm(left[1],right[1])^2;
                    if not base in s[8] then Error("Known class-seven pair law failed"); fi;
                    originVec := List(ExponentsOfPcElement(pc8,base),e->e*One(GF(2)));
                    diff := Concatenation(
                        List(left[2],t->Comm(t,right[1])^2),
                        List(right[2],t->Comm(left[1],t)^2));
                    allchecks := allchecks+Length(diff)+1;
                    if not ForAll(diff,t->t in s[8]) then Error("Weight-seven defect"); fi;
                    diff := List(diff,t->originVec+List(ExponentsOfPcElement(pc8,t),
                                                        e->e*One(GF(2))));
                    mod8 := List(diff,t->t{[1..n8]});
                    sol := SolutionMat(mod8,originVec{[1..n8]});
                    if sol=fail then blocked:=blocked+1; continue; fi;
                    remaining := NullspaceMat(mod8);
                    if originVec+sol*diff<>Zero(originVec) or
                       ForAny(remaining,t->t*diff<>Zero(originVec)) then
                        unresolved := unresolved+1;
                        dimMax := Maximum(dimMax,Length(remaining));
                    fi;
                od;
            od;
        od;
        Print("Through parity kind ",kind,": pairs ",pairCount,
              ", affine checks ",allchecks,", blocked by exact class8 ",blocked,
              ", unresolved degree9 strata ",unresolved,", max dimension ",dimMax,"\n");
    od;
    return [pairCount,allchecks,blocked,unresolved,dimMax];
end;;

C9MarkedResult := C9Marked();;
if C9MarkedResult<>[576,61632,0,0,0] then
    Error("Unexpected marked-pair certification result");
fi;
