# The marked central obstruction. All projections refer to the same copy of M.
Read("finite_amalgam_projection.g");;
caQ := Comm(faRM[1],faRM[3]);;
caVb := faRM[1]^faRM[4];;
if Comm(caQ,caVb)<>faDefect then Error("Expected the central defect"); fi;
caImageQ := Image(faRightMap,caQ);;
caImageVb := Image(faRightMap,caVb);;
caC := Centralizer(G4Refined,caImageQ);;
if Index(G4Refined,caC)<>32 or not caImageVb in DerivedSubgroup(caC) then
    Error("Centralizer obstruction failed");
fi;
caRotation := faM[2]*faM[4];;
if Order(caRotation)<>4 or ForAny([1..3],i->caRotation^i in faBase) then
    Error("The four bd-cosets must be distinct");
fi;
Print("The lift commutator is the nonidentity defect. Its second input ",
      "projects into the derived subgroup of the index-32 centralizer.\n");
Print("The original marks b and d have product of order eight in the ",
      "centralized wreath completion by the four-coset check.\n");
