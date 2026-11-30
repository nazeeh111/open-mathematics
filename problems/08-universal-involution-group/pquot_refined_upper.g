# First compute U, then impose the S4 orbit of a single genuine pair law.
# Run with GAP 4.15.1 and ANUPQ as configured for pquot_upper.g:
# gap -q -b -T -c 'Read("pquot_refined_upper.g"); ForceQuitGap(0);'
G4Class := 13;;
G4Method := "anupq";;
G4ExpectedLogOrder := 280;;
Read("pquot_upper.g");;
G4RefinedMarks := List(GeneratorsOfGroup(G4Presentation),a->Image(G4Epi,a));;

# In G4 the rank-three word 12123121323 is square-one on any
# square-one triple. Apply it to [a,b,c^d], then pair with d.
G4RefinedLift := [1,2,1,2,3,1,2,1,3,2,3];;
G4RefinedRows := Set(List(Arrangements(G4RefinedMarks,4), m->
    (Product([m[1],m[2],m[3]^m[4]]{G4RefinedLift},One(G4Q))*m[4])^4));;
RemoveSet(G4RefinedRows,One(G4Q));
G4RefinedKernel := NormalClosure(G4Q,Subgroup(G4Q,G4RefinedRows));;
G4RefinedEpi := NaturalHomomorphismByNormalSubgroup(G4Q,G4RefinedKernel);;
G4Refined := Range(G4RefinedEpi);;
G4RefinedSeries := LowerCentralSeriesOfGroup(G4Refined);;
G4RefinedRanks := List([1..Length(G4RefinedSeries)-1],i->
    LogInt(Size(G4RefinedSeries[i])/Size(G4RefinedSeries[i+1]),2));;
Print("Refined orbit: ",Length(G4RefinedRows)," images, kernel 2^",
      LogInt(Size(G4RefinedKernel),2),", quotient 2^",
      LogInt(Size(G4Refined),2),"\n");
Print("Refined lower central ranks: ",G4RefinedRanks,"\n");
if Length(G4RefinedRows)<>12 or Size(G4RefinedKernel)<>2^12 or
   Size(G4Refined)<>2^268 or G4RefinedRanks<>[4,6,8,18,24,44,60,60,32,12] then
    Error("Unexpected refined finite upper cover");
fi;
