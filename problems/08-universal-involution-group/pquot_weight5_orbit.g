# Normal closure of the permutation and bounded partial-conjugation
# orbit of [a,b,c,d,a]. Each tuple evaluates a free-product automorphism
# word on the marked cover, without assuming automorphisms of the cover.
#
# In both U (2^280) and the exact class-eight quotient (2^224), the
# permutation seeds already give a quotient of order 2^44 and class 5.
# Depths 0, 1, 2 give respectively 24, 312, 2760 distinct tuples and
# 24, 264, 2016 distinct seed images, with the same quotient each time.
# Equality of the two marked quotients follows by the natural
# epimorphism U -> G4/gamma_9(G4) and matching orders.
#
# For the full Aut(G4)-orbit, this order is a lower bound without an
# automorphism generation hypothesis. Any involution has at most one
# nonzero marking parity, by the six independent commutators in the
# exact class-two quotient. An automorphism therefore permutes the four
# marking parities. All weight-five commutators in the class-five
# quotient depend only on those parities, so every automorphic image
# of the seed vanishes there. If the full orbit has finite index, it
# follows that its quotient is exactly this 2^44 class-five group,
# using the U upper bound on finite images.
#
# Run from this directory with GAP + ANUPQ:
# gap -q -b -T -c 'Read("pquot_weight5_orbit.g"); ForceQuitGap(0);'
# Set G4OrbitAmbient:=8 to repeat on the exact class-eight quotient.

if not IsBound(G4OrbitAmbient) then G4OrbitAmbient := 13; fi;
if not IsBound(G4OrbitDepth) then G4OrbitDepth := 2; fi;
G4Class := G4OrbitAmbient;;
G4Method := "anupq";;
if G4OrbitAmbient=8 then
    G4ExpectedLogOrder := 224;;
else
    G4ExpectedLogOrder := 280;;
fi;
Read("pquot_upper.g");;

G4MarkedImages := List(GeneratorsOfGroup(G4Presentation), a -> Image(G4Epi,a));;
G4Weight5Seed := function(marks)
    local value,i;
    value := marks[1];
    for i in [2,3,4,1] do
        value := Comm(value,marks[i]);
    od;
    return value;
end;;

G4OrbitTuples := Set(Arrangements(G4MarkedImages,4));;
G4OrbitFrontier := ShallowCopy(G4OrbitTuples);;
G4OrbitSeeds := [];;
for G4depth in [0..G4OrbitDepth] do
    UniteSet(G4OrbitSeeds, Set(List(G4OrbitFrontier,G4Weight5Seed)));
    G4OrbitNormal := NormalClosure(G4Q,Subgroup(G4Q,G4OrbitSeeds));
    G4OrbitQuotient := G4Q/G4OrbitNormal;
    Print("Orbit depth ",G4depth,": tuples ",Length(G4OrbitTuples),
          ", distinct seed values ",Length(G4OrbitSeeds),
          ", quotient order 2^",LogInt(Size(G4OrbitQuotient),2),"\n");
    Print("  p-class ",PClassPGroup(G4OrbitQuotient),
          ", ordinary class ",NilpotencyClassOfGroup(G4OrbitQuotient),"\n");
    if G4depth<G4OrbitDepth then
        G4OrbitNext := [];
        for G4tuple in G4OrbitFrontier do
            for G4i in [1..4] do
                for G4j in Difference([1..4],[G4i]) do
                    G4marks := ShallowCopy(G4tuple);
                    G4marks[G4i] := G4marks[G4i]^G4marks[G4j];
                    if not G4marks in G4OrbitTuples then AddSet(G4OrbitNext,G4marks); fi;
                od;
            od;
        od;
        G4OrbitFrontier := G4OrbitNext;
        UniteSet(G4OrbitTuples,G4OrbitNext);
    fi;
od;
