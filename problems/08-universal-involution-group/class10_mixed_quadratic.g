Read("class10_derived_probe.g");;
mqMarks:=List(G4RefinedMarks,x->Image(G4RefinedEpi,x));;
mqX2:=Comm(mqMarks[1],mqMarks[2]);;
mqHeads:=List(Combinations(mqMarks,2),p->Comm(p[1],p[2]));;
if not ForAll(C10DQuadratics,x->ForAny(mqHeads,h->x*h in C10DS[3])) then Error("unaccounted quadratic head"); fi;
mqDirs:=Concatenation(C10DBasis(5),C10DBasis(6));;
mqMod:=ModuloPcgs(C10DS[7],C10DS[9]);;
mqSolve:=function()
    local f,high,rows,null,products,out,feasible,tested,sol,x0,x,y,h,t,v,
        d,dirs,checked,active,rank,comp,first;
    feasible:=0; tested:=0; active:=[]; checked:=0;
    for f in C10DFamilies do
        if not f[1]*mqX2 in C10DS[3] then continue; fi;
        rows:=List(mqDirs,v->C10DVec(mqMod,Comm(v,f[1])));
        null:=List(NullspaceMat(rows),v->C10DMul(mqDirs,v));
        products:=C10DProducts(f[2]); first:=true;
        for h in products do
            x0:=f[1]*h;
            sol:=SolutionMat(rows,C10DVec(mqMod,x0^-2));
            if sol=fail then continue; fi;
            x:=x0*C10DMul(mqDirs,sol); feasible:=feasible+1;
            if not x^2 in C10DS[9] then Error("high square correction failed"); fi;
            for y in mqMarks do
                d:=Comm(x,y)^2; tested:=tested+1;
                if d<>C10DId then
                    Add(active,[x,y,d]); if Length(active)<3 then Print("nonzero baseline, family ",checked+1,"\n"); fi;
                fi;
                if first then
                    for v in null do
                        t:=Comm(x*v,y)^2; tested:=tested+1;
                        if t<>d then Add(active,[x*v,y,t]); fi;
                    od;
                fi;
            od;
            first:=false;
        od;
        checked:=checked+1;
        Print("Cubic family ",checked,": cumulative feasible quartics ",feasible,
            ", defect evaluations ",tested,", active ",Length(active),"\n");
    od;
    if [checked,feasible,tested,Length(active)]<>[16,4096,18944,0] then Error("mixed quadratic check failed"); fi;
    return active;
end;;
mqActive:=mqSolve();;
mqHighChecks:=[];;
for mqY in mqMarks do
    for mqZ in C10DBasis(5) do
        mqVal:=Comm(Comm(mqX2,mqY),Comm(mqX2,mqZ));
        if mqVal<>C10DId then Add(mqHighChecks,[mqY,mqZ,mqVal]); fi;
    od;
od;
Print("Unrestricted high-mark correction failures ",Length(mqHighChecks)," / 96\n");
