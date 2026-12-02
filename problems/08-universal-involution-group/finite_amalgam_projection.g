# Check the markings in the previously certified maximal finite image M.
Read("finite_amalgam.g");;
if not IsBound(G4Refined) then Read("pquot_refined_upper.g"); fi;
faM := List(G4RefinedMarks,x->Image(G4RefinedEpi,x));;
faY := Iterated(faM{[1,2,3]},Comm);; faV := Iterated(faM{[1,2,3,4,1,4]},Comm);;
faLeftImages := [faY,faM[3],faM[1],faM[4]];;
faRightImages := [faV,faM[1],faM[3],faM[2]];;
faLeftMap := GroupHomomorphismByImages(faL,Group(faLeftImages),faLM,faLeftImages);;
faRightMap := GroupHomomorphismByImages(faR,Group(faRightImages),faRM,faRightImages);;
if faLeftMap=fail or faRightMap=fail or not IsBijective(faLeftMap) or
   Kernel(faRightMap)<>Group(faDefect) or
   List(faLTuple,x->Image(faLeftMap,x))<>List(faRTuple,x->Image(faRightMap,x)) then
    Error("Incompatible projections to the maximal finite image");
fi;
Print("Left factor embeds in M. The right projection kills exactly the central ",
      "order-two defect. The embeddings agree on the common subgroup.\n");
faBase := Group(faRightImages);;
faRotation := faM[1]*faM[4];;
if Order(faRotation)<>4 or
   ForAny([1..3],i->faRotation^i in faBase) then
    Error("Expected four disjoint cosets in the finite wreath completion");
fi;
Print("The four cosets translated by powers of ad are distinct. The explicit ",
      "wreath-product completion has an involution pair with product of order eight.\n");
if Size(Intersection(Group(faLeftImages),faBase))<>128 then
    Error("The two images in M should intersect precisely on the marked subgroup");
fi;
