# Set UCFile to the output of upper_central_word_lifts.py before reading.
Read("pquot_refined_upper.g");;
Read(UCFile);;
UCMarks := List(G4RefinedMarks,x->Image(G4RefinedEpi,x));;
UCLeft := function(seq)
    local x,y;
    x := seq[1];
    for y in seq{[2..Length(seq)]} do x := Comm(x,y); od;
    return x;
end;;
UCCumulative := Subgroup(G4Refined,[]);;
UCBasis := [];;
for UCWeight in Reversed([5..10]) do
    UCTerm := G4RefinedSeries[UCWeight];
    UCNext := G4RefinedSeries[UCWeight+1];
    UCLift := Subgroup(G4Refined,[]);
    UCModNext := UCNext;
    UCBasis[UCWeight] := [];
    for UCPerm in Arrangements([1..4],4) do
        for UCWord in UCLayers[UCWeight] do
            UCImage := UCLeft(UCMarks{UCPerm{UCWord}});
            if not UCImage in UCTerm then Error("Image outside its weight"); fi;
            if not UCImage in UCModNext then
                UCModNext := ClosureGroup(UCModNext,UCImage);
                Add(UCBasis[UCWeight],UCPerm{UCWord});
            fi;
            if not UCImage in UCLift then UCLift := ClosureGroup(UCLift,UCImage); fi;
        od;
    od;
    for UCImage in GeneratorsOfGroup(UCLift) do
        if not UCImage in UCCumulative then
            UCCumulative := ClosureGroup(UCCumulative,UCImage);
        fi;
    od;
    Print("Weight ",UCWeight,": layer rank ",
        LogInt(Size(UCLift)/Size(Intersection(UCLift,UCNext)),2),
        " of ",LogInt(Size(UCTerm)/Size(UCNext),2),"; cumulative log order ",
        LogInt(Size(UCCumulative),2)," of ",LogInt(Size(UCTerm),2),"\n");
od;
UCS := UCLeft(UCMarks{[1,2,3,4,1]});;
Print("Image of [a,b,c,d,a] in accumulated certified group: ",UCS in UCCumulative,"\n");
UCNormal := NormalClosure(G4Refined,UCCumulative);;
Print("Normal image log order: ",LogInt(Size(UCNormal),2),"\n");
if IsBound(UCBasisFile) then
    PrintTo(UCBasisFile,"UCBasis := [];;\n");
    for UCWeight in [5..10] do
        AppendTo(UCBasisFile,"UCBasis[",UCWeight,"] := ",UCBasis[UCWeight],";;\n");
    od;
fi;
