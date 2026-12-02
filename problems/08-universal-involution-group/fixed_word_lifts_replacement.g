# Tested fourth marks are [d,u] for square-one simple words u in F.
# Every replacement commutes with d and deletes to one ordinarily.
FLReplacementGroup := FLSimpleGroup;;
FLReplacementWords := [];;
for FLWeight in [1..4] do
    for FLw in Tuples([1..3],FLWeight) do
        if ForAny([2..FLWeight],i->FLw[i]=FLw[i-1]) then continue; fi;
        FLu := FLLeft(FLMarks{FLw});
        if FLu=FLId or FLu in List(FLReplacementWords,p->p[1]) then continue; fi;
        Add(FLReplacementWords,[FLu,FLw]);
        FLNewMark := Comm(FLMarks[4],FLu);
        FLNewMarks := Concatenation(FLMarks{[1..3]},[FLNewMark]);
        for FLw2 in FLSimpleBasis do
            FLvalue := FLLeft(FLNewMarks{FLw2});
            if not FLvalue in FLReplacementGroup then
                FLReplacementGroup := ClosureGroup(FLReplacementGroup,FLvalue);
                Print("Replacement lift [u,outer] = ",[FLw,FLw2],", rank ",
                    LogInt(Size(FLReplacementGroup),2),"\n");
            fi;
        od;
    od;
od;
Print("Simple square-one substituends tested: ",Length(FLReplacementWords),", replacement image rank ",
    LogInt(Size(FLReplacementGroup),2),"\n");
