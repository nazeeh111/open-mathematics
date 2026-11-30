# Targeted mixed-pair tests in the refined class-ten cover.
Read("pquot_refined_upper.g");;
C10MixedGroup := G4Refined;;
C10MixedSeries := G4RefinedSeries;;
C10MixedMarks := List(G4RefinedMarks,x->Image(G4RefinedEpi,x));;
C10MixedId := One(G4Refined);;

C10MixedVectors := function(e)
    return List(e,x->x*One(GF(2)));
end;;

C10MixedElement := function(basis, v)
    return Product(List([1..Length(basis)],i->basis[i]^Int(v[i])),C10MixedId);
end;;

C10MixedWeightFourTables := function()
    local g,s,pc4,pc8,pc10,epi9,weights,row,m,a,values,i,j;
    g := C10MixedGroup; s := C10MixedSeries;
    pc4 := Pcgs(s[4]){[1..18]};
    epi9 := NaturalHomomorphismByNormalSubgroup(g,s[9]);
    pc8 := Pcgs(Image(epi9,s[8]));
    pc10 := Pcgs(s[10]);
    weights := Concatenation(List([1..18],i->[i]),Combinations([1..18],2));
    for row in weights do
        a := Product(pc4{row},C10MixedId);
        values := List(C10MixedMarks,m->ExponentsOfPcElement(pc10,Comm(a,m)^2));
        i := ExponentsOfPcElement(pc8,Image(epi9,a^2));
        Print("C10W4 ",row[1]," ",Last(row)," ",
              Sum([1..Length(i)],j->2^(j-1)*i[j])," ",
              JoinStringsWithSeparator(List(values,v->String(Sum([1..Length(v)],
                                                          i->2^(i-1)*v[i])))," "), "\n");
    od;
end;;

C10MixedWeightThree := function()
    local g,s,id,pc3,pc4,pc5,pc7,pc8,epi8,epi9,cubes,a,h,rows7,rows8,
      target7,sol7,base,free7,heads,u,start8,sol8,free8,m,tested,feasible,
      attempts,active,potential,v;
    g := C10MixedGroup; s := C10MixedSeries; id := C10MixedId;
    pc3 := Pcgs(s[3]); pc4 := Pcgs(s[4]); pc5 := Pcgs(s[5]);
    if not ForAll(pc3,x->x^2 in s[6]) or not ForAll(pc4,x->x^2 in s[8]) or
       not ForAll(pc5,x->x^2 in s[10]) or not IsElementaryAbelian(s[6]) then
        Error("Unexpected square depths in the refined cover");
    fi;
    if not ForAll(pc3{[9..Length(pc3)]},x->x in s[4]) or
       not ForAll(pc4{[19..Length(pc4)]},x->x in s[5]) or
       not ForAll(pc5{[25..Length(pc5)]},x->x in s[6]) then
        Error("Expected lower-central pc coordinates");
    fi;
    pc4 := pc4{[1..18]}; pc5 := pc5{[1..24]};
    epi8 := NaturalHomomorphismByNormalSubgroup(g,s[8]);
    epi9 := NaturalHomomorphismByNormalSubgroup(g,s[9]);
    pc7 := Pcgs(Image(epi8,s[7]));
    pc8 := Pcgs(Image(epi9,s[8]));
    cubes := [id];
    for a in pc3{[1..8]} do Append(cubes,List(cubes,h->h*a)); od;
    tested:=0; feasible:=0; attempts:=0; active:=0;
    for a in cubes{[2..Length(cubes)]} do
        if not a^2 in s[7] then continue; fi;
        rows7 := List(pc4,h->C10MixedVectors(ExponentsOfPcElement(pc7,
            Image(epi8,Comm(h,a)))));
        target7 := C10MixedVectors(ExponentsOfPcElement(pc7,Image(epi8,a^-2)));
        sol7 := SolutionMat(rows7,target7);
        if sol7=fail then continue; fi;
        base := a*C10MixedElement(pc4,sol7);
        free7 := List(NullspaceMat(rows7),v->C10MixedElement(pc4,v));
        Print("Weight3 feasible cubic, weight4 directions: ",Length(free7),"\n");
        rows8 := List(pc5,h->C10MixedVectors(ExponentsOfPcElement(pc8,
            Image(epi9,Comm(h,a)))));
        free8 := List(NullspaceMat(rows8),v->C10MixedElement(pc5,v));
        heads := [base];
        for h in free7 do Append(heads,List(heads,u->u*h)); od;
        for u in heads do
            tested:=tested+1;
            if not u^2 in s[8] then Error("Invalid square-through-seven representative"); fi;
            sol8 := SolutionMat(rows8,C10MixedVectors(ExponentsOfPcElement(pc8,
                Image(epi9,u^-2))));
            if sol8=fail then continue; fi;
            feasible:=feasible+1;
            start8 := u*C10MixedElement(pc5,sol8);
            if not start8^2 in s[9] then Error("Invalid square-through-eight representative"); fi;
            for m in C10MixedMarks do
                potential := Comm(start8,m)^2<>id or
                    ForAny(free8,h->Comm(start8*h,m)^2<>id);
                attempts:=attempts+Length(free8)+1;
                if not potential then continue; fi;
                active:=active+1;
            od;
        od;
    od;
    Print("Weight3/4 prefixes / weight8-feasible: ",tested," / ",feasible,
          "; affine tests ",attempts,"; active ",active,"\n");
    return [tested,feasible,attempts,active];
end;;

C10MixedWeightFourTables();;
C10MixedResult := C10MixedWeightThree();;
if C10MixedResult<>[768,768,33792,0] then
    Error("Unexpected weight-three mixed-pair result");
fi;
