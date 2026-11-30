Read("residual_module_action.g");;
nwNinePc:=ModuloPcgs(G4RefinedSeries[9],G4RefinedSeries[10]);;
nwTargets:=List([95,182,233],k->rmPack(rmCoords(nwNinePc,
    Product(Filtered([1..8],i->QuoInt(k,2^(i-1)) mod 2=1),i->rmBPC[i],One(msG)))));;
nwRepresentatives:=[[One(msG),[]]];;
for nwLevel in [1..9] do
    nwPc:=ModuloPcgs(G4RefinedSeries[nwLevel],G4RefinedSeries[nwLevel+1]);
    nwSeen:=NewDictionary(0,true); nwNext:=[];
    for nwPair in nwRepresentatives do
        for nwI in [1..4] do
            if nwLevel=1 then nwVal:=msMarks[nwI]; else nwVal:=Comm(nwPair[1],msMarks[nwI]); fi;
            nwKey:=rmPack(rmCoords(nwPc,nwVal));
            if nwKey<>0 and LookupDictionary(nwSeen,nwKey)=fail then
                nwW:=Concatenation(nwPair[2],[nwI]);
                AddDictionary(nwSeen,nwKey,nwW); Add(nwNext,[nwVal,nwW]);
            fi;
        od;
    od;
    nwRepresentatives:=nwNext;
od;
Print("targets ",nwTargets,", distinct nonzero simple ninth values ",Length(nwNext),"\n");
for nwTarget in nwTargets do
    nwEntry:=LookupDictionary(nwSeen,nwTarget);
    if nwEntry<>fail then Print("single ",nwEntry,"\n"); fi;
    for nwPair in nwNext do
        nwDiff:=rmPack(List([0..Length(nwPc)-1],i->(QuoInt(nwTarget,2^i) mod 2)*One(rmField))+rmCoords(nwPc,nwPair[1]));
        nwPartner:=LookupDictionary(nwSeen,nwDiff);
        if nwPartner<>fail then Print("double ",nwPair[2]," ",nwPartner,"\n"); break; fi;
    od;
od;
for nwTarget in [95,182,233] do
    nwExp:=Sum(Filtered([1..8],i->QuoInt(nwTarget,2^(i-1)) mod 2=1),i->rmBExp[i]);
    Print("basis expression ",nwTarget," ",rmNine{Filtered([1..32],i->not IsZero(nwExp[i]))},"\n");
od;
