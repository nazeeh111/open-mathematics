# Set CLFile to the output of central_word_lifts.py.
Read("pquot_refined_upper.g");;
Read(CLFile);;
CLM := G4Refined;;
CLMarks := List(G4RefinedMarks,x->Image(G4RefinedEpi,x));;
CLAll := Subgroup(CLM,[]);;
CLWeight10 := CLAll;;
CLTop := G4RefinedSeries[10];;
CLLeft := function(seq)
    local x,y;
    x := seq[1];
    for y in seq{[2..Length(seq)]} do x := Comm(x,y); od;
    return x;
end;;
CLCheck := x->x^2=One(CLM) and ForAll(CLMarks,y->Comm(x,y)=One(CLM));;
CLDirectGroup := Subgroup(CLM,[]);;
for CLPerm in Arrangements([1..4],4) do
    for CLWord in CLWords do
        CLValue := CLLeft(CLMarks{CLPerm{CLWord}});
        if not CLCheck(CLValue) then
            Error("Ordinary central certificate failed its image check");
        fi;
        if not CLValue in CLAll then
            CLAll := ClosureGroup(CLAll,CLValue);
            Print("Independent central word: ",CLPerm{CLWord},"\n");
        fi;
        if CLWord in CLDirectWords and not CLValue in CLDirectGroup then
            CLDirectGroup := ClosureGroup(CLDirectGroup,CLValue);
        fi;
        if Length(CLWord)=10 and not CLValue in CLWeight10 then
            CLWeight10 := ClosureGroup(CLWeight10,CLValue);
        fi;
    od;
od;
Print("Certified central images: rank ",LogInt(Size(CLAll),2),
    "; direct weight 10 rank ",LogInt(Size(CLWeight10),2),
    "; top intersection rank ",LogInt(Size(Intersection(CLAll,CLTop)),2),
    " of ",LogInt(Size(CLTop),2),"\n");
Print("Direct-only rank ",LogInt(Size(CLDirectGroup),2),"\n");
if Size(CLAll)<>2^12 or CLAll<>CLTop then Error("Expected full tenth-term span"); fi;
