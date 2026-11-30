# Coordinates for the elementary kernel of the marked upper-to-lower cover.
Read("central_marked_series.g");;
if not IsElementaryAbelian(G4RefinedSeries[9]) or not IsElementaryAbelian(msB) then Error("elementary layers required"); fi;
rmField:=GF(2);;
rmCoords:=function(pc,x)
    return List(ExponentsOfPcElement(pc,x),n->n*One(rmField));
end;;
rmWord:=function(m,w)
    local v,i;
    v:=m[w[1]];
    for i in w{[2..Length(w)]} do v:=Comm(v,m[i]); od;
    return v;
end;;
rmWords:=List([1..4],i->[i]);;
rmNine:=[];;
for rmLevel in [2..10] do
    rmHigh:=G4RefinedSeries[rmLevel+1];;
    rmPc:=ModuloPcgs(G4RefinedSeries[rmLevel],rmHigh);;
    rmBase:=[];; rmNext:=[];;
    for rmPrev in rmWords do
        rmPrefix:=rmWord(msMarks,rmPrev);
        for rmI in [1..4] do
            rmV:=Comm(rmPrefix,msMarks[rmI]);
            rmRow:=rmCoords(rmPc,rmV);
            if IsEmpty(rmBase) or RankMat(Concatenation(rmBase,[rmRow]))>Length(rmBase) then
                if not IsZero(rmRow) then Add(rmBase,rmRow); Add(rmNext,Concatenation(rmPrev,[rmI])); fi;
            fi;
        od;
    od;
    if Length(rmNext)<>Length(rmPc) then Error("basis incomplete"); fi;
    rmWords:=rmNext;
    if rmLevel=9 then rmNine:=rmWords; fi;
od;
rmAll:=Concatenation(rmNine,rmWords);;
rmPC:=Pcgs(G4RefinedSeries[9]);;
rmBasis:=List(rmAll,w->rmCoords(rmPC,rmWord(msMarks,w)));;
rmBPC:=Pcgs(msB);;
rmBRows:=List(rmBPC,x->rmCoords(rmPC,x));;
rmBExp:=List(rmBRows,row->SolutionMat(rmBasis,row));;
rmAction:=function(m)
    local rows,output;
    rows:=List(rmAll,w->rmCoords(rmPC,rmWord(m,w)));
    output:=List(rmBExp*rows,row->SolutionMat(rmBRows,row));
    if fail in output or RankMat(output)<>Length(output) then Error("kernel not preserved"); fi;
    return output;
end;;
rmMats:=[rmAction(msMarks{[2,1,3,4]}),rmAction(msMarks{[2,3,4,1]})];;
for rmI in [1..4] do
    rmTuple:=ShallowCopy(msMarks); rmTuple[rmI]:=rmTuple[rmI]^msMarks[(rmI mod 4)+1];
    Add(rmMats,rmAction(rmTuple));
od;
rmModule:=GModuleByMats(rmMats,rmField);;
Print("Module composition dimensions: ",List(MTX.CompositionFactors(rmModule),x->MTX.Dimension(x)),"\n");
rmClosure:=function(rows)
    local n,m;
    rows:=BaseMat(rows);
    repeat
        n:=Length(rows);
        for m in rmMats do rows:=BaseMat(Concatenation(rows,rows*m)); od;
    until n=Length(rows);
    return rows;
end;;
rmUnit:=IdentityMat(Length(rmBPC),rmField);;
rmSubdims:=List(rmUnit,v->Length(rmClosure([v])));;
Print("Marked-orbit dimensions of kernel pc basis: ",rmSubdims,"\n");

rmPack:=row->Sum([1..Length(row)],i->Int(row[i])*2^(i-1));;
Print("Matrices ",List(rmMats,m->List(m,rmPack)),"\n");
rmTop:=List(Pcgs(G4RefinedSeries[10]),x->rmPack(rmCoords(rmBPC,x)));;
Print("Top ",rmTop,"\n");
rmComm:=List(msMarks,m->List(rmBPC,x->rmPack(rmCoords(rmBPC,Comm(x,m)))));;
Print("Bracket ",rmComm,"\n");
rmR5:=msNprimes[1];;
for rmI in [1..5] do rmR5:=CommutatorSubgroup(rmR5,msG); od;
Print("Fifth kernel ",List(Pcgs(Intersection(msB,rmR5)),x->rmPack(rmCoords(rmBPC,x))),"\n");
