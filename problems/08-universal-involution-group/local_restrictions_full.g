# Test complete marked maps, not just order and nilpotency class.
Read("one_edge_descent.g");;
if not edgeScan.complete or not IsEmpty(edgeScan.defects) then
    Error("Expected full one-edge affine certificate");
fi;
if IsBound(lrFullTemplates) and lrFullTemplates then
    Read("local_restrictions_templates.g");
else
    Read("local_restrictions.g");
fi;
Read("matching_admissibility.g");;
lrMatchingEpi:=EpimorphismQuotientSystem(
    PQuotient(G4MatchPresentation,2,G4MatchClass,1024,"combinatorial"));;
lrMatchingRange:=Range(lrMatchingEpi);;
lrMatchingMarks:=List(GeneratorsOfGroup(G4MatchPresentation),x->Image(lrMatchingEpi,x));;
lrFullScan := function(source, marks, tuples, tag)
    local tests, failures, m, s, maps;
    tests:=0; failures:=[];
    for m in tuples do
        s:=Subgroup(G4Refined,m);
        maps:=GroupHomomorphismByImages(source,s,marks,m);
        tests:=tests+1;
        if maps=fail then Add(failures,m); fi;
        if tests mod 100=0 then Print(tag," checked ",tests,"\n"); fi;
    od;
    Print(tag,": ",tests," marked maps checked; failures ",Length(failures),"\n");
    return failures;
end;;
lrFiniteFailures:=lrFullScan(edgeCandidate,edgeCandidateMarks,lrConfigs[1],"One-edge admissible");
lrOrdinaryFailures:=lrFullScan(lrMatchingRange,lrMatchingMarks,lrConfigs[2],"Disjoint-pair");
