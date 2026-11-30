Read("pquot_refined_upper.g");;
Read("pquot_rank3_words.g");;
leM:=List(G4RefinedMarks,x->Image(G4RefinedEpi,x));;
leG:=G4Refined;;
lePool:=ShallowCopy(leM);;
for leTriple in Combinations(leM,3) do
    for leW in G4Rank3Words do AddSet(lePool,Product(leTriple{leW})); od;
od;
leRun:=function(m)
    local s,layer,pi,base,pc,one,checks,first,directions,classes,c,q,x,
       v,rows,sol,b,vec,elt,odd,y,defect,n;
    s:=Subgroup(leG,m);layer:=LowerCentralSeriesOfGroup(s)[4];
    if not IsElementaryAbelian(layer) then Error("local layer must be elementary"); fi;
    pi:=NaturalHomomorphismByNormalSubgroup(s,layer);base:=Range(pi);
    pc:=Pcgs(layer);one:=One(leG);checks:=0;first:=0;directions:=0;
    vec:=v->List(ExponentsOfPcElement(pc,v),z->z*One(GF(2)));
    elt:=v->PcElementByExponentsNC(pc,List(v,Int));
    for q in AsSSortedList(base) do
        if q^2<>One(base) then continue; fi;
        x:=PreImagesRepresentative(pi,q);
        rows:=List(pc,b->vec(b^x*b)); sol:=SolutionMat(rows,vec(x^-2));
        if sol=fail then continue; fi;
        x:=x*elt(sol); first:=first+1;
        for b in Concatenation([one],List(NullspaceMat(rows),elt)) do
            v:=x*b;
            if v^2<>one then Error("not square-one"); fi;
            directions:=directions+1;
            if b=one then classes:=lePool; else classes:=leM; fi;
            for y in classes do
                defect:=(v*y)^4;checks:=checks+1;
                if defect<>one then
                    Print("DEFECT local order ",Size(s)," x ",ExponentsOfPcElement(Pcgs(leG),v),
                        " y ",ExponentsOfPcElement(Pcgs(leG),y)," top? ",
                        defect in G4RefinedSeries[10],"\n"); return defect;
                fi;
            od;
        od;
    od;
    Print("Local order log ",LogInt(Size(s),2)," fibres ",first," directions ",directions,
          " external tests ",checks," all passed\n");
    return one;
end;;
leRun([leM[1],Comm(leM[1],leM[2]),leM[3],leM[4]]);;
