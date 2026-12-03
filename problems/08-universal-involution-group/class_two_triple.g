# Exact finite local model for [Y,c]=1 and <Y,c,a> of class two.
edgeDefineOnly:=true;;
Read("one_edge_descent.g");;
Unbind(edgeDefineOnly);
cfQ:=hFinal;; cfMarks:=hFinalMarks;;
cfA:=cfMarks[3];; cfC:=cfMarks[2];; cfY:=cfMarks[1];;
cfRows:=[Comm(Comm(cfY,cfA),cfC),Comm(Comm(cfA,cfC),cfY)];;
cfDrop:=function(rows)
    local map;
    if not IsEmpty(rows) then
        map:=NaturalHomomorphismByNormalSubgroup(cfQ,NormalClosure(cfQ,Group(rows)));
        cfQ:=Range(map);
        cfMarks:=List(cfMarks,x->Image(map,x));
    fi;
end;;
cfDrop(cfRows);
cfAmbientMarks:=List(G4RefinedMarks,x->Image(G4RefinedEpi,x));;
cfAmbientY:=Comm(Comm(cfAmbientMarks[1],cfAmbientMarks[2]),cfAmbientMarks[3]);;
cfAmbientLocal:=Group(cfAmbientY,cfAmbientMarks[3],cfAmbientMarks[1],cfAmbientMarks[4]);;
Print("Actual marked local subgroup in M: order 2^",LogInt(Size(cfAmbientLocal),2),"\n");
cfCheck:=function(q,m)
    local word,eval,a,c,d,y;
    y:=m[1]; c:=m[2]; a:=m[3]; d:=m[4];
    eval:=function(suffix)
        local value,i,ms;
        value:=y;
        ms:=[a,y,c,d];
        for i in suffix do value:=Comm(value,ms[i+1]); od;
        return value;
    end;
    Print("Class-two triple cover: order 2^",LogInt(Size(q),2),", class ",
          NilpotencyClassOfGroup(q),", triple order ",Size(Group(y,c,a)),"\n");
    Print("0123020=0120320: ",eval([3,0,2,0])=eval([0,3,2,0]),"\n");
    for word in [[3,0,3,2,0],[3,0,2,3,0],[3,0,3,2,3]] do
        Print("Prefix 012 followed by ",word,": trivial ",eval(word)=One(q),"\n");
    od;
end;;
cfCheck(cfQ,cfMarks);
for cfRound in [1..4] do
    if Length(LowerCentralSeriesOfGroup(cfQ))<4 then
        Error("Need a fourth term for affine test");
    fi;
    cfScan:=edgeAffineScan(cfQ,32768);;
    if not cfScan.complete then Error("Unexpected incomplete scan"); fi;
    if IsEmpty(cfScan.defects) then Print("All pairs verified\n"); break; fi;
    cfDrop(cfScan.defects);
    cfCheck(cfQ,cfMarks);
od;
if Size(cfQ) <> 2^33 or NilpotencyClassOfGroup(cfQ) <> 6 or
   not IsEmpty(cfScan.defects) then
    Error("Class-two triple upper model did not reach the certified group");
fi;
cfRoot := Iterated(cfMarks{[1,4,3,4]},Comm);;
cfInner := Iterated(cfMarks{[3,4,2]},Comm);;
if not IsOne(Comm(cfRoot,cfInner)) then
    Error("Failed local commutation for the six-root subgroup");
fi;
if IsBound(CFCasesFile) then
Read(CFCasesFile);;
CFEval:=function(t,m)
    if IsInt(t) then return m[t]; fi;
    return Comm(CFEval(t[1],m),CFEval(t[2],m));
end;;
CFGood:=[];;
for CFCase in CFTests do
    CFVals:=List(CFCase[3],t->CFEval(t,cfMarks));;
    if CFVals[1]=Product(CFVals{[2..Length(CFVals)]},One(cfQ)) then
        Add(CFGood,CFCase);
    fi;
od;
Print("Class-two-triple tests ",Length(CFTests),"; successes ",CFGood,"\n");
fi;
