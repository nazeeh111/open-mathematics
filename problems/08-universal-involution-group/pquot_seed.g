# Quotients of the known exhaustive maximal finite 2-quotient of F.
# Every finite 2-quotient of a seed quotient of F factors through the
# corresponding quotient of G4Q. Conversely these quotients of G4Q are
# finite 2-images of the seed presentations.
#
# Verified: the permutation seed quotient has order 2^48 and ordinary
# and 2-class 6. With the 12 one-step partial conjugations it has order
# 2^28 and ordinary and 2-class 5. Ordinary finiteness remains open.
# Run from this directory with GAP and ANUPQ:
# gap -q -b -T -c 'Read("pquot_seed.g"); ForceQuitGap(0);'
G4Class := 13;;
G4Method := "anupq";;
G4ExpectedLogOrder := 280;;
Read("pquot_upper.g");;

G4MarkedImages := List(GeneratorsOfGroup(G4Presentation), a -> Image(G4Epi,a));;
G4Seed := function(marks)
    return Comm(marks[1],marks[1]^(marks[2]*marks[3]));
end;;
G4SeedList := Set(List(Arrangements(G4MarkedImages,4), G4Seed));;
G4SeedNormal := NormalClosure(G4Q,Subgroup(G4Q,G4SeedList));;
G4SeedQuotient := G4Q/G4SeedNormal;;
Print("Permutation seed list distinct values: ",Length(G4SeedList),"\n");
Print("Permutation seed normal closure order: 2^",LogInt(Size(G4SeedNormal),2),"\n");
Print("Permutation seed quotient order: 2^",LogInt(Size(G4SeedQuotient),2),"\n");
Print("Permutation seed quotient p-class: ",PClassPGroup(G4SeedQuotient),"\n");
Print("Permutation seed quotient ordinary class: ",NilpotencyClassOfGroup(G4SeedQuotient),"\n");

if not IsBound(G4PartialConjugations) then G4PartialConjugations := true; fi;
if G4PartialConjugations then
    G4PartialSeeds := ShallowCopy(G4SeedList);;
    for G4i in [1..4] do
        for G4j in Difference([1..4],[G4i]) do
            G4marks := ShallowCopy(G4MarkedImages);
            G4marks[G4i] := G4marks[G4i]^G4marks[G4j];
            UniteSet(G4PartialSeeds,Set(List(Arrangements(G4marks,4),G4Seed)));
        od;
    od;
    G4PartialNormal := NormalClosure(G4Q,Subgroup(G4Q,G4PartialSeeds));;
    G4PartialQuotient := G4Q/G4PartialNormal;;
    Print("Partial-conjugation seed list distinct values: ",Length(G4PartialSeeds),"\n");
    Print("Partial-conjugation seed quotient order: 2^",LogInt(Size(G4PartialQuotient),2),"\n");
    Print("Partial-conjugation seed quotient p-class: ",PClassPGroup(G4PartialQuotient),"\n");
    Print("Partial-conjugation seed quotient ordinary class: ",NilpotencyClassOfGroup(G4PartialQuotient),"\n");
fi;
