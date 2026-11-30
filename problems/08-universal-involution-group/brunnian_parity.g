# Check self-conjugate commutators and the pairing on the weight-five orbit
# in the finite cover. Nonzero cover outputs alone do not transfer to G.
G4Method := "anupq";;
G4Class := 13;;
G4ExpectedLogOrder := 280;;
Read("pquot_upper.g");;
G4M := List(GeneratorsOfGroup(G4Presentation), a->Image(G4Epi,a));;
G4T := Comm(Comm(Comm(G4M[1],G4M[2]),G4M[3]),G4M[4]);;
G4Par := List(Combinations([1..4]), subset->Product(List(subset,i->G4M[i]),One(G4Q)));;
Print("Brunnian noncommuting parity positions: ",Filtered([1..Length(G4Par)],i->Comm(G4T,G4T^G4Par[i])<>One(G4Q)),"\n");
G4Five := List(Arrangements(G4M,4), m->Comm(Comm(Comm(Comm(m[1],m[2]),m[3]),m[4]),m[1]));;
G4Pairs := Set(List(Combinations(G4Five,2), pair->Comm(pair[1],pair[2])));;
Print("Weight-five pair subgroup order: ", Size(Subgroup(G4Q,G4Pairs)), "\n");
