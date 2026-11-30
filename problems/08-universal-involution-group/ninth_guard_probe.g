# Compare exported tree identities and actual simple commutators in U'.
# PYTHONDONTWRITEBYTECODE=1 python3 ninth_guard_probe.py --guards > /tmp/ninth_guards.g
# gap -q -b -T -c 'G4NinthFile:="/tmp/ninth_guards.g";; Read("ninth_guard_probe.g"); ForceQuitGap(0);'
Read("pquot_refined_upper.g");;
Read(G4NinthFile);;
G4NinthId := One(G4Refined);;
G4NinthMark := List(G4RefinedMarks,x->Image(G4RefinedEpi,x));;
G4NinthTop := G4RefinedSeries[10];;
G4NinthFirst := fail;;
G4NinthRows := [];;
G4NinthOutside := 0;;
G4NinthCounts := [0,0,0];;
G4NinthRecord := function(x,cat,details)
    if x=G4NinthId then return; fi;
    AddSet(G4NinthRows,x);
    G4NinthCounts[cat] := G4NinthCounts[cat]+1;
    if not x in G4NinthTop then
        G4NinthOutside := G4NinthOutside+1;
        if G4NinthFirst=fail then
            G4NinthFirst := details;
            Print("First genuine relator outside gamma10: ",details,"\n");
        fi;
    fi;
end;;
for G4NinthPerm in Arrangements([1..4],4) do
    G4NinthImages := G4NinthMark{G4NinthPerm};
    G4NinthValues := Concatenation([G4NinthId],G4NinthImages);
    for G4NinthNode in G4NinthDefs do
        Add(G4NinthValues,Comm(G4NinthValues[1+G4NinthNode[1]],
                              G4NinthValues[1+G4NinthNode[2]]));
    od;
    for G4NinthR in G4NinthRelations do
        G4NinthRecord(Comm(G4NinthValues[1+G4NinthR[1]],
            G4NinthValues[1+G4NinthR[2]])*G4NinthValues[1+G4NinthR[3]]^-1,
            1,[G4NinthPerm,G4NinthR]);
    od;
    for G4NinthR in G4NinthZero do
        G4NinthRecord(G4NinthValues[1+G4NinthR],2,[G4NinthPerm,G4NinthR]);
    od;
    for G4NinthWord in G4NinthWords do
        G4NinthW := G4NinthImages[G4NinthWord[1]];
        for G4NinthLetter in G4NinthWord{[2..Length(G4NinthWord)]} do
            G4NinthW := Comm(G4NinthW,G4NinthImages[G4NinthLetter]);
        od;
        G4NinthRecord(G4NinthW,3,[G4NinthPerm,G4NinthWord]);
    od;
od;
# Independent three-variable substitutions by marks and their six pair
# commutators. Every input is square-one in G4; G3 has class four.
G4NinthSub := Concatenation(G4NinthMark,
    List(Combinations([1..4],2),p->Comm(G4NinthMark[p[1]],G4NinthMark[p[2]])));;
G4NinthSubWeights := [1,1,1,1,2,2,2,2,2,2];;
G4NinthSubChecks := 0;;
G4NinthSubFailures := 0;;
for G4NinthT in Combinations([1..10],3) do
    for G4NinthW5 in Tuples([1..3],5) do
        if Length(Set(G4NinthW5))<>3 or
           ForAny([2..5],i->G4NinthW5[i]=G4NinthW5[i-1]) then continue; fi;
        G4NinthInput := G4NinthT{G4NinthW5};
        if Sum(G4NinthSubWeights{G4NinthInput})>9 then continue; fi;
        G4NinthW := G4NinthSub[G4NinthInput[1]];
        for G4NinthL in G4NinthInput{[2..5]} do
            G4NinthW := Comm(G4NinthW,G4NinthSub[G4NinthL]);
        od;
        G4NinthSubChecks := G4NinthSubChecks+1;
        if G4NinthW<>G4NinthId then
            G4NinthSubFailures := G4NinthSubFailures+1;
            G4NinthRecord(G4NinthW,2,["rank-three class-four",G4NinthInput]);
        fi;
    od;
od;
Print("Direct weighted rank-three tests: ",G4NinthSubChecks,
      ", failures ",G4NinthSubFailures,"\n");
# Both two-edge commutation patterns have genuine universal class five.
# Among the ten source words, certify an edge when a mark belongs to
# the defining pair of a pair commutator.
G4NinthIndexPairs := Combinations([1..4],2);;
G4NinthEdges := function(source)
    local edge, a,b,count;
    count := 0;
    for edge in Combinations(source,2) do
        a := edge[1]; b := edge[2];
        if a<=4 and b>4 and a in G4NinthIndexPairs[b-4] then count:=count+1; fi;
    od;
    return count;
end;;
G4NinthSixWords := Filtered(Tuples([1..4],6),w->Length(Set(w))=4 and
    ForAll([2..6],i->w[i]<>w[i-1]));;
G4NinthSixChecks := 0;;
G4NinthSixFailures := 0;;
G4NinthFourSources := Filtered(Combinations([1..10],4),s->G4NinthEdges(s)>=2);;
for G4NinthT in G4NinthFourSources do
    for G4NinthW6 in G4NinthSixWords do
        G4NinthInput := G4NinthT{G4NinthW6};
        if Sum(G4NinthSubWeights{G4NinthInput})>9 then continue; fi;
        G4NinthW := G4NinthSub[G4NinthInput[1]];
        for G4NinthL in G4NinthInput{[2..6]} do
            G4NinthW := Comm(G4NinthW,G4NinthSub[G4NinthL]);
        od;
        G4NinthSixChecks := G4NinthSixChecks+1;
        if G4NinthW<>G4NinthId then
            G4NinthSixFailures := G4NinthSixFailures+1;
            G4NinthRecord(G4NinthW,2,["two-edge class-five",G4NinthInput]);
        fi;
    od;
od;
Print("Direct weighted two-edge tests: ",G4NinthSixChecks,
      " across ",Length(G4NinthFourSources)," source tuples; failures ",
      G4NinthSixFailures,"\n");
Print("Failures by tree equality, tree zero, simple zero: ",G4NinthCounts,"\n");
Print("Nonidentity relator images: ",Length(G4NinthRows),
      "; tests outside gamma10: ",G4NinthOutside,"\n");
G4NinthKernel := NormalClosure(G4Refined,Subgroup(G4Refined,G4NinthRows));;
Print("Quotient by tested genuine relators: 2^",LogInt(Size(G4Refined/G4NinthKernel),2),"\n");
