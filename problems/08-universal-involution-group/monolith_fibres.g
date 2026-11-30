# Probe exact square-one liftability by conjugacy in the smallest tested monolith.
MonolithIndices := [2];;
Read("monolith_probe.g");;
MonolithData := MonolithCandidates[1];;
MonolithGroup := MonolithData[1];;
MonolithTarget := MonolithData[3];;
MonolithSeries := LowerCentralSeriesOfGroup(MonolithGroup);;
MonolithLayer := MonolithSeries[First([1..10],i->IsElementaryAbelian(MonolithSeries[i]))];;
repeat
    MonolithBigger := Omega(Centre(Centralizer(MonolithGroup,MonolithLayer)),2);
    if Size(MonolithBigger)=Size(MonolithLayer) then break; fi;
    if not IsSubgroup(MonolithBigger,MonolithLayer) or not IsNormal(MonolithGroup,MonolithBigger) then
        Error("Invalid enlarged elementary normal layer");
    fi;
    MonolithLayer := MonolithBigger;
until false;
MonolithProjection := NaturalHomomorphismByNormalSubgroup(MonolithGroup,MonolithLayer);;
MonolithBase := Range(MonolithProjection);;
MonolithLayerPc := Pcgs(MonolithLayer);;
MonolithToVector := x->List(ExponentsOfPcElement(MonolithLayerPc,x),b->b*One(GF(2)));;
MonolithToElement := v->PcElementByExponentsNC(MonolithLayerPc,List(v,Int));;
Print("Monolith elementary layer/base exponents: ",LogInt(Size(MonolithLayer),2),
      " ",LogInt(Size(MonolithBase),2),"\n");

MonolithSquareClasses := Filtered(ConjugacyClasses(MonolithBase),
    cl->Representative(cl)^2=One(MonolithBase));;
Print("Square-one projected conjugacy classes: ",Length(MonolithSquareClasses),"\n");

MonolithFibres := [];;
MonolithX := fail;;
for MonolithClass in MonolithSquareClasses do
    MonolithQ := Representative(MonolithClass);
    MonolithX := PreImagesRepresentative(MonolithProjection,MonolithQ);
    MonolithRows := List(MonolithLayerPc,a->MonolithToVector(a^MonolithX*a));
    MonolithSolution := SolutionMat(MonolithRows,MonolithToVector(MonolithX^-2));
    if MonolithSolution<>fail then
        MonolithLift := MonolithX*MonolithToElement(MonolithSolution);
        if MonolithLift^2<>One(MonolithGroup) then Error("Square-lift solution failed"); fi;
        Add(MonolithFibres,[MonolithQ,MonolithLift,NullspaceMat(MonolithRows),Size(MonolithClass)]);
    fi;
od;
Print("Liftable projected conjugacy classes: ",Length(MonolithFibres),
      ", projected elements in them: ",Sum(MonolithFibres,f->f[4]),
      ", unordered representative-class pairs: ",
      Length(MonolithFibres)*(Length(MonolithFibres)+1)/2,"\n");

# Exact defect detection for each reported fibre against the four marked
# involutions. This does not exhaust pairs of arbitrary involution fibres.
MonolithFibreAgainstProbes := function(probes)
    local group, id, pc, marks, pair, fibre, x, y, g, a, r, powers, actual,
          candidate, count, lifting, i;
    group := MonolithGroup;
    marks := probes;
    pc := Pcgs(group);
    id := One(group);
    count := 0;
    for fibre in MonolithFibres do
        x := fibre[2];
        for y in marks do
            count := count+1;
            r := x*y;
            if r^4<>id then
                actual := x;
            else
                actual := fail;
                powers := [r,r^2,r^3];
                if ForAny(MonolithLayerPc,a->a^powers[2]<>a) then
                    for g in fibre[3] do
                        a := MonolithToElement(g)^y;
                        a := a*(a^r);
                        if a*(a^powers[2])<>id then
                            actual := x*MonolithToElement(g);
                            break;
                        fi;
                    od;
                fi;
            fi;
            if actual<>fail then
                pair := [actual,y];
                if actual^2<>id or y^2<>id or (actual*y)^4=id then
                    Error("Invalid explicit defect");
                fi;
                if not MonolithTarget in NormalClosure(group,
                    Subgroup(group,[(actual*y)^4])) then Error("Target survived defect"); fi;
                Print("Monolith 2 defect after ",count," fibre/probe tests: ",
                      List(pair,z->ExponentsOfPcElement(pc,z)),"\n");
                # A failed immediate lift is decisive. A failed later
                # representative may be repaired by choosing a different lift.
                for candidate in pair do
                    lifting := candidate;
                    for i in Reversed([1..Length(MonolithData[5])]) do
                        lifting := PreImagesRepresentative(MonolithData[5][i],lifting);
                        if lifting^2<>One(Source(MonolithData[5][i])) then
                            Print("Selected lift fails square at central step ",i,
                                  "; immediate nonliftability: ",
                                  i=Length(MonolithData[5]),"\n");
                            break;
                        elif i=1 then
                            Print("Found explicit square-one lift in U'.\n");
                        fi;
                    od;
                od;
                return true;
            fi;
        od;
    od;
    Print("No defect in ",count," complete representative-fibre/probe tests.\n");
    return false;
end;;
MonolithProbeList := ShallowCopy(MonolithData[2]);;
MonolithPc := Pcgs(MonolithGroup);;
MonolithBins := List([1..16],i->[]);;
MonolithVector := fail;;
for MonolithFibre in MonolithFibres do
    MonolithVector := ExponentsOfPcElement(MonolithPc,MonolithFibre[2]);
    MonolithBin := 1+Sum([1..4],i->2^(i-1)*MonolithVector[i]);
    Add(MonolithBins[MonolithBin],MonolithFibre);
od;
MonolithRandom := RandomSource(IsMersenneTwister,297613);;
for MonolithBin in MonolithBins do
    if IsEmpty(MonolithBin) then continue; fi;
    Sort(MonolithBin,function(a,b) return a[4]<b[4]; end);
    for MonolithFibre in [MonolithBin[1],Last(MonolithBin)] do
        MonolithG := PcElementByExponentsNC(MonolithPc,
            List(MonolithPc,g->Random(MonolithRandom,[0,1])));
        MonolithY := MonolithFibre[2]^MonolithG;
        if MonolithY^2<>One(MonolithGroup) then Error("Bad probe"); fi;
        if not MonolithY in MonolithProbeList then Add(MonolithProbeList,MonolithY); fi;
    od;
od;
while Length(MonolithProbeList)<28 do
    MonolithFibre := Random(MonolithRandom,MonolithFibres);
    MonolithY := MonolithFibre[2];
    if not MonolithY in MonolithProbeList then Add(MonolithProbeList,MonolithY); fi;
od;
Print("Square-one probes: ",Length(MonolithProbeList)," (first four are marks)\n");
MonolithFibreAgainstProbes(MonolithProbeList);
