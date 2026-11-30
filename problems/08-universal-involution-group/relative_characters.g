# The image of H=<s^P> in the exact maximal finite image.
Read("pquot_weight5_pairing.g");;
rcIndices:=List([[1,2,3,4],[2,1,3,4],[3,1,2,4],[4,1,2,3]],
                 p->Position(G4PairWords,p));;
rcWords:=G4PairValues{rcIndices};;
rcS:=rcWords[1];;
rcImage:=NormalClosure(G4PairLayer,Subgroup(G4PairLayer,[rcS]));;
rcBasis:=Concatenation([rcS],List(rcWords{[2..4]},t->Comm(rcS,t)));;
if Size(rcImage)<>16 or not IsElementaryAbelian(rcImage)
    or Subgroup(G4PairLayer,rcBasis)<>rcImage then
    Error("the four indicated elements must form a basis of the marked normal closure");
fi;
Print("Image of H: elementary abelian of order 16; verified four-element basis.\n");
