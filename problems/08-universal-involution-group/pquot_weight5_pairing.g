# Run in the result folder using the GAP/ANUPQ setup of pquot_refined_upper.g.
Read("pquot_refined_upper.g");;
G4PairMarks := List(G4RefinedMarks,x->Image(G4RefinedEpi,x));;
G4PairWords := Arrangements([1..4],4);;
G4PairValues := List(G4PairWords,function(p)
    local a,b,c,d;
    a:=G4PairMarks[p[1]]; b:=G4PairMarks[p[2]];
    c:=G4PairMarks[p[3]]; d:=G4PairMarks[p[4]];
    return Comm(Comm(Comm(Comm(a,b),c),d),a);
end);;
G4PairBasis := TrivialSubgroup(G4Refined);;
for ij in Combinations([1..Length(G4PairWords)],2) do
    G4PairValue := Comm(G4PairValues[ij[1]],G4PairValues[ij[2]]);
    if not G4PairValue in G4PairBasis then
        G4PairBasis := ClosureGroup(G4PairBasis,G4PairValue);
        Print("basis pair ",G4PairWords{ij},"\n");
    fi;
od;
G4PairDerived := DerivedSubgroup(G4RefinedSeries[5]);;
if G4PairBasis<>G4PairDerived or Size(G4PairBasis)<>64 or
   not IsElementaryAbelian(G4PairBasis) or
   not IsSubgroup(G4RefinedSeries[10],G4PairBasis) then
    Error("weight-five pairing check failed");
fi;
Print("Verified: the six seed brackets span the derived subgroup of gamma_5.\n");
G4PairLayer := G4RefinedSeries[5];;
G4PairCentre := Centre(G4PairLayer);;
if Index(G4PairLayer,G4PairCentre)<>16 or
   Index(G4PairLayer,Centralizer(G4PairLayer,G4PairValues[1]))<>8 then
    Error("unexpected centralizer indices in the fifth term");
fi;
Print("Index of the centre in gamma_5: 16; seed orbit under gamma_5: 8.\n");
G4PairCentralizer := Centralizer(G4Refined,G4PairValues[1]);;
Print("Full seed orbit in the upper cover: ",Index(G4Refined,G4PairCentralizer),"\n");
