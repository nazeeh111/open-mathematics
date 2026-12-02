# Conjugation on the marked overlap, using the compact left and right factors.
Read("finite_amalgam_factors.g");;
ofLoad := function(row)
    local g;
    g := PcGroupCode(row[1],row[2]);
    return [g,List(row[3],r->PcElementByExponentsNC(Pcgs(g),r))];
end;;
ofLeft := ofLoad(FAData[1]);; ofLM := ofLeft[2];;
ofI := Group(ofLM[3],ofLM[2],ofLM[1],Iterated(ofLM{[1,4,3,4]},Comm));;

# First control all subgroup conjugations, without an order restriction.
ofControl := function(a,i)
    local classes,elems,reps,ids,groups,profiles,s,t,h,images,bound,inner,n;
    classes := ConjugacyClasses(i); elems := Elements(i);
    reps := List(classes,Representative);
    if ForAny(Combinations(reps,2),p->IsConjugate(a,p[1],p[2])) then
        Error("Ambient group merges element classes");
    fi;
    ids := List(elems,x->PositionProperty(classes,c->x in c));
    groups := List(ConjugacyClassesSubgroups(i),Representative);
    profiles := List(groups,h->SortedList(List(Elements(h),x->ids[Position(elems,x)])));
    for s in [1..Length(groups)] do
        h := groups[s];
        for t in [1..s-1] do
            if profiles[s]=profiles[t] and IsConjugate(a,h,groups[t]) then
                Error("Ambient group merges subgroup classes");
            fi;
        od;
        inner := Index(Normalizer(i,h),Centralizer(i,h));
        images := List(GeneratorsOfGroup(h),x->Intersection(h,AsList(ConjugacyClass(i,x))));
        bound := Product(images,Size);
        if bound>inner then
            n := Normalizer(a,h);
            if Index(n,Centralizer(n,h))<>inner then Error("Extra subgroup automorphism"); fi;
        fi;
    od;
    if Length(classes)<>38 or Length(groups)<>782 then Error("Wrong overlap"); fi;
    return groups;
end;;
ofSubgroups := ofControl(ofLeft[1],ofI);;

# On a normalized subgroup retain each order-two action with no square-one
# lift in I. Choose just enough input images to exclude every lift in I.
ofCores := function(i,groups)
    local elems,sq,cores,h,gens,n,actions,inside,target,u,pool,key,chosen,x,
          scores,p,inputs,total;
    elems := Elements(i); sq := Filtered(elems,t->IsOne(t^2)); cores := []; total := 0;
    for h in groups do
        gens := GeneratorsOfGroup(h); n := Elements(Normalizer(i,h));
        actions := List(n,t->List(gens,x->x^t));
        inside := Set(List(Filtered(n,t->IsOne(t^2)),t->List(gens,x->x^t)));
        for target in Difference(Set(actions),inside) do
            u := n[Position(actions,target)];
            if ForAll(gens,x->x^(u^2)=x) then
                total := total+1; pool := sq; chosen := []; inputs := Elements(h);
                while not IsEmpty(pool) do
                    scores := List(inputs,x->Number(pool,t->x^t=x^u));
                    x := inputs[Position(scores,Minimum(scores))];
                    Add(chosen,x); pool := Filtered(pool,t->x^t=x^u);
                od;
                key := Minimum(List(elems,t->Set(List(chosen,x->[x^t,(x^u)^t]))));
                AddSet(cores,key);
            fi;
        od;
    od;
    if total<>770 then Error("Unexpected number of actions"); fi;
    Print(total," involutive actions without a square-one lift in I; ",
          Length(cores)," distinct restrictions to test.\n");
    return cores;
end;;

# Return a square-one element inducing the specified map, or fail after all
# cosets of an elementary abelian normal layer have been tested.
ofLift := function(g,layer,pairs)
    local h,quot,pc,vec,base,q,t,values,rhs,rows,e,row,j,sol,ans,p,
          inputs,targets,lower,upper;
    if not IsElementaryAbelian(layer) or not IsNormal(g,layer) then Error("Bad layer"); fi;
    h := NaturalHomomorphismByNormalSubgroup(g,layer); quot := Range(h); pc := Pcgs(layer);
    vec := z->ExponentsOfPcElement(pc,z)*One(GF(2));
    inputs := List(pairs,p->p[1]); targets := List(pairs,p->p[2]);
    lower := List(inputs,x->Image(h,x)); upper := List(targets,x->Image(h,x));
    base := Filtered(Elements(quot),q->IsOne(q^2) and List(lower,x->x^q)=upper);
    for q in base do
        t := PreImagesRepresentative(h,q); values := List(inputs,x->x^t);
        rhs := vec(t^2);
        for j in [1..Length(values)] do Append(rhs,vec(values[j]^-1*targets[j])); od;
        rows := [];
        for e in pc do
            row := vec(e^t*e);
            for p in values do Append(row,vec(e^p*e)); od;
            Add(rows,row);
        od;
        sol := SolutionMat(rows,rhs);
        if sol<>fail then
            ans := t*PcElementByExponentsNC(pc,List(sol,Int));
            if not IsOne(ans^2) or List(inputs,x->x^ans)<>targets then Error("Bad lift"); fi;
            return ans;
        fi;
    od;
    return fail;
end;;
ofLayer := First(LowerCentralSeriesOfGroup(ofLeft[1]),IsElementaryAbelian);;
ofTests := ofCores(ofI,ofSubgroups);;
if ForAny(ofTests,p->ofLift(ofLeft[1],ofLayer,p)<>fail) then Error("New involution action"); fi;
Print("The overlap controls left subgroup conjugations, also with square-one conjugators.\n");

# Count transfers in B and B0 and those supplied by I and its conjugates of F.
ofRight := ofLoad(FAData[2]);; ofRM := ofRight[2];;
ofJ := Group(ofRM[2],ofRM[3],Iterated(ofRM{[2,4,3]},Comm),ofRM[1]);;
ofF := Group(ofRM{[2,3,4]});;
ofCommon := Group(ofRM[2],ofRM[3],Iterated(ofRM{[2,4,3]},Comm));;
if Size(ofF)<>2048 or Size(ofCommon)<>32 or Intersection(ofJ,ofF)<>ofCommon then
    Error("Unexpected common subgroup of the two genuine sources of conjugators");
fi;
ofFree := function(i,f)
    local sq,fs,pairs,x,y,targets,h;
    sq := Filtered(Elements(i),x->IsOne(x^2)); fs := Filtered(Elements(f),x->IsOne(x^2));
    pairs := [];
    for x in sq do
        targets := Set(List(sq,t->x^t));
        if x in f then targets := Union(targets,Intersection(sq,Set(List(fs,t->x^t)))); fi;
        for y in targets do if y<>x then Add(pairs,[x,y]); fi; od;
    od;
    return Set(Concatenation(List(pairs,p->List(Elements(i),h->[p[1]^h,p[2]^h]))));
end;;
ofCount := function(g,i)
    local classes,sq,total,c,x,targets;
    classes := Filtered(ConjugacyClasses(i),c->Order(Representative(c))=2);
    sq := Filtered(Elements(g),t->IsOne(t^2)); total := 0;
    for c in classes do
        x := Representative(c);
        targets := Intersection(Elements(i),Set(List(sq,t->x^t)));
        total := total+Size(c)*(Length(targets)-1);
    od;
    return total;
end;;
ofMap := NaturalHomomorphismByNormalSubgroup(ofRight[1],Group(Iterated(ofRM{[1,3,4,3]},Comm)));;
if Size(Image(ofMap,ofJ))<>128 or ofCount(ofRight[1],ofJ)<>200 or
   ofCount(Range(ofMap),Image(ofMap,ofJ))<>200 or Length(ofFree(ofJ,ofF))<>162 then
    Error("Right transfer counts failed");
fi;
Print("B and B0 realize the same 200 ordered distinct transfers; I and F supply 162.\n");
