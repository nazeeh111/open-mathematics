# Targeted square-one pair search. Failure is a certificate, passing is a sample.
if not IsBound(MonolithIndices) then MonolithIndices := [1,2]; fi;
Read("monolith_probe.g");;

MonolithQuickDefect := function(data,seed)
    local group, marks, target, pc, id, rs, sample, g, h, x, y, defect, tested,
          series, layer, bigger, i, j, topindex;
    group := data[1];
    marks := data[2];
    target := data[3];
    pc := Pcgs(group);
    id := One(group);
    rs := RandomSource(IsMersenneTwister,seed);
    sample := Set(marks);
    for g in pc do
        x := g;
        while x^2<>id do x := x^2; od;
        if x<>id then AddSet(sample,x); fi;
    od;
    tested := 0;
    for i in [1..320] do
        g := PcElementByExponentsNC(pc,List(pc,z->Random(rs,[0,1])));
        if g<>id and g^2=id then
            AddSet(sample,g);
        else
            h := Random(rs,sample);
            AddSet(sample,h^g);
        fi;
        x := Product(List([1..3],j->Random(rs,sample)),id);
        if x<>id and x^2=id then AddSet(sample,x); fi;
    od;
    Print("Square-one sample size: ",Length(sample),"\n");
    for i in [1..Length(sample)] do
        x := sample[i];
        for j in [1..i-1] do
            y := sample[j];
            tested := tested+1;
            defect := (x*y)^4;
            if defect<>id then
                if not target in NormalClosure(group,Subgroup(group,[defect])) then
                    Error("Monolith target missing from defect closure");
                fi;
                Print("Defect after ",tested," sample pairs; target dies. Exponents ",
                      ExponentsOfPcElement(pc,x)," / ",
                      ExponentsOfPcElement(pc,y),"\n");
                return true;
            fi;
        od;
    od;
    Print("No defect in ",tested," sample pairs.\n");
    series := LowerCentralSeriesOfGroup(group);
    topindex := First([1..10],i->IsElementaryAbelian(series[i]));
    layer := series[topindex];
    repeat
        bigger := Omega(Centre(Centralizer(group,layer)),2);
        if Size(bigger)=Size(layer) then break; fi;
        if not IsSubgroup(bigger,layer) or not IsNormal(group,bigger) then
            Error("Invalid enlarged elementary normal layer");
        fi;
        layer := bigger;
    until false;
    Print("Elementary normal layer rank ",LogInt(Size(layer),2),
          ", affine base 2^",LogInt(Size(group)/Size(layer),2),"\n");
    return false;
end;;

for MonolithData in MonolithCandidates do
    MonolithQuickDefect(MonolithData,20261129);
od;
