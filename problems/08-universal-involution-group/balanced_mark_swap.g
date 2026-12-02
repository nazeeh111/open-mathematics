# Check the rank-three corrections and the balanced adjacent-model identity.
if not IsBound(G4AdjLiteralMarks) then Read("matching_adjacent_admissibility.g"); fi;
bsT := G4AdjLiteralMarks[1];; bsX := G4AdjLiteralMarks[2];;
bsZ := G4AdjLiteralMarks[3];; bsD := G4AdjLiteralMarks[4];;
bsWord := {x,d,z}->Iterated([x,d,z,d],Comm);;
bsV := bsWord(bsX,bsD,bsZ);;
bsOther := bsWord(bsX*bsT,bsD,bsZ);;
bsCorrection := Iterated([bsT,bsD,bsX,bsZ,bsD],Comm);;
if Size(Group(G4AdjLiteralMarks))<>2^18 or
   bsWord(bsX*bsT,bsD,bsZ*bsT)<>bsV or
   bsV*bsOther<>bsCorrection or
   not IsCentral(G4AdjAdmissibleCandidate,bsCorrection) then
    Error("Balanced substitution or correction failed");
fi;
bsF := Group(bsX,bsD,bsZ);;
if Size(bsF)<>2048 then Error("Missing exact rank-three complement"); fi;
bsA := bsX;; bsB := bsD;; bsC := bsZ;;
bsY := Iterated([bsA,bsB,bsC],Comm);;
bsYp := Iterated([bsA,bsC,bsB],Comm);;
bsK := bsY*bsYp;;
bsNew := [bsA*bsK,bsC,bsB];;
if not IsOne(bsK^2) or not IsOne(Comm(bsA,bsK)) or not IsOne(Comm(bsY,bsK)) or
   Iterated(bsNew,Comm)<>bsYp or Iterated(bsNew{[1,3,2]},Comm)<>bsY then
    Error("Correction on the rank-three subgroup failed");
fi;
Print("Balanced correction fixes the weight-six word and interchanges the two defects.\n");
