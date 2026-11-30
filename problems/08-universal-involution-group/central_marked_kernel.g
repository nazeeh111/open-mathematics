# Compute the same central normal-closure quotient inside the finite upper cover.
Read("pquot_refined_upper.g");;
cmMark:=Image(G4RefinedEpi,G4RefinedMarks[1]);;
cmN:=NormalClosure(G4Refined,Subgroup(G4Refined,[cmMark]));;
cmDerived:=DerivedSubgroup(cmN);;
cmRelations:=CommutatorSubgroup(cmDerived,G4Refined);;
cmQ:=G4Refined/cmRelations;;
Print("Central marked kernel rank: ",LogInt(Index(cmDerived,cmRelations),2),"\n");
Print("Quotient order exponent: ",LogInt(Size(cmQ),2),"\n");
cmLC:=LowerCentralSeriesOfGroup(cmQ);;
Print("Lower central ranks: ",List([1..Length(cmLC)-1],i->LogInt(Index(cmLC[i],cmLC[i+1]),2)),"\n");
if Size(cmQ)<>2^150 or List([1..Length(cmLC)-1],i->LogInt(Index(cmLC[i],cmLC[i+1]),2))<>[4,6,8,18,21,33,33,21,6] then
    Error("unexpected central marked quotient");
fi;
