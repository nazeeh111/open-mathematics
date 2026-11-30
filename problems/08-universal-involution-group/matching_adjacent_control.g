# Rank-three local centrality check and finite upper bound for two
# adjacent commuting pairs. Run with GAP and ANUPQ:
# gap -q -b -T -c 'Read("matching_adjacent_control.g"); ForceQuitGap(0);'
Read("pquot_refined_upper.g");;
G4AdjImage := List(G4RefinedMarks,x->Image(G4RefinedEpi,x));;

# Equality with the exact 2^11 order certifies that this three-mark
# deletion quotient is the exact universal rank-three group.
G4AdjDelete := NormalClosure(G4Refined,Subgroup(G4Refined,[G4AdjImage[4]]));;
G4AdjEpi3 := NaturalHomomorphismByNormalSubgroup(G4Refined,G4AdjDelete);;
G4AdjRank3 := Range(G4AdjEpi3);;
if Size(G4AdjRank3)<>2^11 then Error("Expected the exact rank-three group"); fi;
G4AdjMark3 := List(G4AdjImage{[1,2,3]},x->Image(G4AdjEpi3,x));;
G4AdjD8 := Subgroup(G4AdjRank3,G4AdjMark3{[2,3]});;
G4AdjZ3 := (G4AdjMark3[2]*G4AdjMark3[3])^2;;
G4AdjD := G4AdjMark3[1];;
G4AdjCentral3 := G4AdjD*G4AdjD^G4AdjZ3;;
if Size(G4AdjD8)<>8 or not ForAll(Elements(G4AdjD8),
    h->Comm(G4AdjCentral3,G4AdjD^h)=One(G4AdjRank3)) then
    Error("Rank-three local centrality failed");
fi;
Print("Exact rank-three check: all eight D8 conjugates commute with d*d^z.\n");

G4AdjRelations := [Comm(G4AdjImage[1],G4AdjImage[2]),
                   Comm(G4AdjImage[1],G4AdjImage[3])];;
G4AdjKernel := NormalClosure(G4Refined,Subgroup(G4Refined,G4AdjRelations));;
G4AdjEpi := NaturalHomomorphismByNormalSubgroup(G4Refined,G4AdjKernel);;
G4AdjQ := Range(G4AdjEpi);;
G4AdjMarks := List(G4AdjImage,x->Image(G4AdjEpi,x));;
G4AdjSeries := LowerCentralSeriesOfGroup(G4AdjQ);;
Print("Adjacent finite upper cover: order 2^",LogInt(Size(G4AdjQ),2),
      ", class ",Length(G4AdjSeries)-1,"\n");
Print("Adjacent lower central ranks: ",List([1..Length(G4AdjSeries)-1],i->
     LogInt(Size(G4AdjSeries[i])/Size(G4AdjSeries[i+1]),2)),"\n");

G4AdjH := Elements(Subgroup(G4AdjQ,G4AdjMarks{[1,2,3]}));;
G4AdjZ := (G4AdjMarks[2]*G4AdjMarks[3])^2;;
G4AdjCentral := G4AdjMarks[4]*G4AdjMarks[4]^G4AdjZ;;
G4AdjRows := Set(List(G4AdjH,h->Comm(G4AdjCentral,G4AdjMarks[4]^h)));;
RemoveSet(G4AdjRows,One(G4AdjQ));
G4AdjSecond := NormalClosure(G4AdjQ,Subgroup(G4AdjQ,G4AdjRows));;
G4AdjFinal := G4AdjQ/G4AdjSecond;;
Print("After genuine centrality relations: ",Length(G4AdjRows),
      " nonidentity relators, upper order 2^",LogInt(Size(G4AdjFinal),2),
      ", class ",NilpotencyClassOfGroup(G4AdjFinal),"\n");
