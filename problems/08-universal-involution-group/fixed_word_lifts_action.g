# Test whether elementary conjugations of the fourth mark enlarge the fixed image.
# Set FLSimpleFile and read fixed_word_lifts_simple.g before reading this script.
FLOrbit := FLSimpleGroup;;
if IsBound(FLUseCombined) and FLUseCombined then FLOrbit := FLSection; fi;
FLOldOrbit := 0;;
FLRound := 0;;
while FLOldOrbit<>Size(FLOrbit) do
    FLOldOrbit := Size(FLOrbit);
    FLRound := FLRound+1;
    for FLj in [1..3] do
        FLActionMarks := Concatenation(FLMarks{[1..3]},[FLMarks[4]^FLMarks[FLj]]);
        FLAction := GroupHomomorphismByImages(FLM,FLM,FLMarks,FLActionMarks);
        if FLAction=fail or not IsBijective(FLAction) then Error("Expected marking automorphism"); fi;
        FLOrbit := ClosureGroup(FLOrbit,Image(FLAction,FLOrbit));
        Print("Fixed-image orbit round ",FLRound,", mark ",FLj,", dimension ",
            LogInt(Size(FLOrbit),2),"\n");
    od;
od;

# A square-one central multiplier z in an exact three-mark group gives
# another substitution d -> dz. If it is an automorphism there, its
# inverse extends by fixing the complementary mark.
FLIA := 0;;
for FLPair in Combinations([1..3],2) do
    FLLocalMarks := FLMarks{Concatenation(FLPair,[4])};
    FLLocal := Subgroup(FLM,FLLocalMarks);
    if Size(FLLocal)<>2^11 then Error("Expected exact local triple"); fi;
    FLLocalN := NormalClosure(FLLocal,Subgroup(FLLocal,[FLMarks[4]]));
    for FLz in Elements(Intersection(Centre(FLLocal),FLLocalN)) do
        if FLz=FLId or FLz^2<>FLId then continue; fi;
        FLNewMark := FLMarks[4]*FLz;
        FLLocalAction := GroupHomomorphismByImages(FLLocal,FLLocal,FLLocalMarks,
            Concatenation(FLLocalMarks{[1,2]},[FLNewMark]));
        if FLLocalAction=fail or not IsBijective(FLLocalAction) then continue; fi;
        FLAction := GroupHomomorphismByImages(FLM,FLM,FLMarks,
            Concatenation(FLMarks{[1..3]},[FLNewMark]));
        if FLAction=fail or not IsBijective(FLAction) then Error("Expected extended automorphism"); fi;
        FLIA := FLIA+1;
        if not IsSubgroup(FLOrbit,Image(FLAction,FLOrbit)) then
            Print("Central-multiplier basis increases the fixed-image dimension on pair ",FLPair,
                " to ",LogInt(Size(ClosureGroup(FLOrbit,Image(FLAction,FLOrbit))),2),"\n");
        fi;
    od;
od;
Print("Validated local central-multiplier substitutions: ",FLIA,"\n");
