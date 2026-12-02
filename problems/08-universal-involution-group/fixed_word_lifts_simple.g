# Evaluate independently certified simple fixed words and their S3 orbit.
# Generate FLSimpleFile with fixed_word_lifts.py before running this script.
Read("fixed_word_lifts.g");;
Read(FLSimpleFile);;
FLPriorRank := LogInt(Size(FLSection),2);;
FLSimpleGroup := Subgroup(FLM,[]);;
FLSimpleCount := 0;;
FLSimpleBasis := [];;
for FLPerm in Arrangements([1,2,3],3) do
    FLSub := Concatenation(FLPerm,[4]);
    for FLw in FLSimpleWords do
        FLvalue := FLLeft(FLMarks{FLSub{FLw}});
        FLAdd(FLvalue,["combined certificate",FLSub{FLw}]);
        if not FLvalue in FLSimpleGroup then
            FLSimpleGroup := ClosureGroup(FLSimpleGroup,FLvalue);
            Add(FLSimpleBasis,FLSub{FLw});
            Print("Independent simple lift, rank ",LogInt(Size(FLSimpleGroup),2),
                "; word certificate ",["ordinary local calculus",FLSub{FLw}],"\n");
        fi;
        FLSimpleCount := FLSimpleCount+1;
    od;
od;
if Size(FLSimpleGroup)<>2^33 then Error("Unexpected simple lift rank"); fi;
FLProduct := ClosureGroup(FLF,FLSection);;
if Size(FLProduct)<>Size(FLF)*Size(FLSection) then Error("Expected a product section"); fi;
Print("Ordinary commutator scan: ",Length(FLSimpleWords)," certified words and ",
    FLSimpleCount," relabelings; image rank ",LogInt(Size(FLSimpleGroup),2),"\n");
Print("Pattern-only rank ",FLPriorRank,", combined rank ",LogInt(Size(FLSection),2),
      ", direct product section order 2^",LogInt(Size(FLProduct),2),"\n");
