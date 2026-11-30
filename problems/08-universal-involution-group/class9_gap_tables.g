# Export the degree-nine marked basis and projected marker-fibre equations.
C9GapSkipAffine := true;;
Read("class9_gap_probe.g");;

C9Number := e->Sum([1..Length(e)],i->2^(i-1)*e[i]);;

C9MarkedBasis := function()
    local entries, next, d, pc, rank, space, rows, w, i, value, exps, v;
    entries := List([1..4],i->[C9GapMarks[i],[i]]);
    for d in [2..9] do
        pc := Pcgs(C9GapSeries[d]);
        rank := LogInt(Size(C9GapSeries[d])/Size(C9GapSeries[d+1]),2);
        if rank<Length(pc) and
           not ForAll(pc{[rank+1..Length(pc)]},x->x in C9GapSeries[d+1]) then
            Error("Expected a lower-central pc basis");
        fi;
        space := GF(2)^rank;
        rows := [];
        next := [];
        for w in entries do
            for i in [1..4] do
                value := Comm(w[1],C9GapMarks[i]);
                exps := ExponentsOfPcElement(pc,value){[1..rank]};
                v := List(exps,j->j*One(GF(2)));
                if not v in Subspace(space,rows) then
                    Add(rows,v);
                    Add(next,[value,Concatenation(w[2],[i])]);
                fi;
            od;
        od;
        if Length(next)<>rank then Error("Marked commutators did not span"); fi;
        entries := next;
    od;
    for w in entries do
        Print("C9Basis ",JoinStringsWithSeparator(List(w[2],String),""),
              " ",C9Number(ExponentsOfPcElement(pc,w[1])),"\n");
    od;
end;;

C9ProjectedMarkers := function()
    local top, cpc, epi, ppc, id, i, j, x, y, rows, norm, bases, seen, u,
        q, d, v, space, check;
    top := C9GapSeries[9];
    cpc := Pcgs(top);
    epi := NaturalHomomorphismByNormalSubgroup(C9GapLayer,top);
    ppc := Pcgs(Range(epi));
    id := C9GapId;
    space := GF(2)^Length(cpc);
    for i in [1..4] do
        x := C9GapMarks[i];
        rows := List(C9GapPc,u->List(ExponentsOfPcElement(ppc,Image(epi,u^x*u)),
            e->e*One(GF(2))));
        bases := [];
        seen := [];
        for v in NullspaceMat(rows) do
            u := PcElementByExponentsNC(C9GapPc,List(v,Int));
            q := ExponentsOfPcElement(cpc,u^x*u);
            check := List(q,e->e*One(GF(2)));
            if not check in Subspace(space,seen) then
                Add(seen,check);
                Add(bases,[u,C9Number(q)]);
            fi;
        od;
        for j in [1..4] do
            y := C9GapMarks[j];
            for v in bases do
                d := (x*v[1]*y)^4;
                if not d in top then Error("Class-eight pair law failed"); fi;
                Print("C9Affine ",i," ",j," ",v[2]," ",
                    C9Number(ExponentsOfPcElement(cpc,d)),"\n");
            od;
        od;
    od;
end;;
C9MarkedBasis();;
C9ProjectedMarkers();;
