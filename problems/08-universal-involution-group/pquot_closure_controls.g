# Normal-closure orders in the exact class-eight quotient.
# Verified orders: N([a,b]) has order 2^117, N([a,b,c]) has order 2^81.
# Exactness of the 2^224 ambient class-eight quotient follows from the
# matching admissible lower model and the exponent-2 upper computation.
# Run from this directory with GAP and ANUPQ:
# gap -q -b -T -c 'Read("pquot_closure_controls.g"); ForceQuitGap(0);'
G4Class := 8;;
G4Method := "anupq";;
G4ExpectedLogOrder := 224;;
Read("pquot_upper.g");;

G4MarkedImages := List(GeneratorsOfGroup(G4Presentation), a -> Image(G4Epi,a));;
G4ab := Comm(G4MarkedImages[1],G4MarkedImages[2]);;
G4abc := Comm(G4ab,G4MarkedImages[3]);;
for G4entry in [["[a,b]",G4ab],["[a,b,c]",G4abc]] do
    G4K := NormalClosure(G4Q,Subgroup(G4Q,[G4entry[2]]));;
    Print("N(",G4entry[1],") order: 2^",LogInt(Size(G4K),2),
          ", quotient order: 2^",LogInt(Size(G4Q/G4K),2),"\n");
od;
for G4case in [[G4ab,G4MarkedImages[3]*G4MarkedImages[4]],
               [G4abc,G4MarkedImages[1]*G4MarkedImages[4]]] do
    G4test := Comm(G4case[1],G4case[1]^G4case[2]);;
    if IsOne(G4test) then Error("Expected a noncommuting conjugate in class eight"); fi;
od;
Print("Both single- and double-bracket normal closures have noncommuting conjugates in class eight.\n");
