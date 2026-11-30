# Probe the finite cover using additional relators that are true in G4.
# Run from this directory with GAP and ANUPQ:
# gap -q -b -T -c 'Read("pquot_true_word_probe.g"); ForceQuitGap(0);'

G4Class := 13;;
G4Method := "anupq";;
G4ExpectedLogOrder := 280;;
Read("pquot_upper.g");;
Read("pquot_rank3_words.g");;
G4ProbeAmbient := G4Q;;
G4ProbeId := One(G4ProbeAmbient);;
G4ProbeMarks := List(GeneratorsOfGroup(G4Presentation), a -> Image(G4Epi,a));;

G4ProbeRelations := [];;
G4ProbeFirst := fail;;
G4ProbeMinimum := fail;;
G4ProbeMinProof := fail;;
G4ProbeMinLength := infinity;;
G4ProbeRecord := function(relator, description)
    if relator=G4ProbeId then return false; fi;
    AddSet(G4ProbeRelations,relator);
    if G4ProbeFirst=fail then
        G4ProbeFirst := description;
        Print("First nonidentity genuine relator: ",description,"\n");
    fi;
    return true;
end;;

# Bracketing two square-one words again yields a square-one word in G4.
# Include every marking letter in each step, even where the new value
# is known to vanish in G4. Equal values in the cover need be tested once.
G4ProbeLayer := Set(G4ProbeMarks);;
for G4Weight in [2..10] do
    G4ProbeLayer := Set(Flat(List(G4ProbeLayer, x ->
        List(G4ProbeMarks, a -> Comm(x,a)))));
    G4ProbeSquareFailures := 0;
    for G4ProbeValue in G4ProbeLayer do
        if G4ProbeRecord(G4ProbeValue^2,["simple commutator square",G4Weight]) then
            G4ProbeSquareFailures := G4ProbeSquareFailures+1;
        fi;
    od;
    Print("Simple weight ",G4Weight,": values ",Length(G4ProbeLayer),
          ", nontrivial squares ",G4ProbeSquareFailures,"\n");
od;

G4ProbeSorted := List(SortedList(G4ProbeMarks),x->Position(G4ProbeMarks,x));;
G4ProbePairs := List(Combinations([1..4],2), p->G4ProbeSorted{p});;
G4ProbeDerived := List(G4ProbePairs,p->Comm(G4ProbeMarks[p[1]],G4ProbeMarks[p[2]]));;
G4ProbeWords := Concatenation(G4Marks,
    List(G4ProbePairs,p->Comm(G4Marks[p[1]],G4Marks[p[2]])),
    List([1..4],i->G4Marks[i]^G4Marks[1+(i mod 4)]));;
G4ProbeConjugates := List([1..4],i ->
    G4ProbeMarks[i]^G4ProbeMarks[1+(i mod 4)]);;

G4ProbeTemplates := function(pool, required, templates, partners)
    local tuple, word, indices, w, partner, s, sqfail, pairfail, checks,
        dedup, literal;
    sqfail := 0; pairfail := 0; checks := 0;
    dedup := [];
    for indices in Arrangements([1..Length(pool)],3) do
        if not ForAny(indices,i->i in required) then continue; fi;
        tuple := pool{indices};
        for word in templates do
            w := Product(tuple{word},G4ProbeId);
            if w in dedup then continue; fi;
            AddSet(dedup,w);
            s := w^2;
            if G4ProbeRecord(s,["rank-three template square",indices,word]) then
                sqfail := sqfail+1;
            fi;
            for partner in [1..Length(partners)] do
                checks := checks+1;
                if G4ProbeRecord((w*partners[partner])^4,["rank-three involution pair",indices,word,partner]) then
                    pairfail := pairfail+1;
                    literal := G4Normalize(Product(G4ProbeWords{indices{word}},One(G4F))*
                                           G4ProbeWords[partner]);
                    if Length(LetterRepAssocWord(literal))<G4ProbeMinLength then
                        G4ProbeMinimum := literal;
                        G4ProbeMinLength := Length(LetterRepAssocWord(literal));
                        G4ProbeMinProof := [G4ProbeWords{indices},word,G4ProbeWords[partner]];
                    fi;
                fi;
            od;
        od;
    od;
    Print("Template phase: distinct values ",Length(dedup),
          ", bad squares ",sqfail,", bad pairs ",pairfail,
          ", pair checks ",checks,"\n");
end;;

G4ProbeTemplates(Concatenation(G4ProbeMarks,G4ProbeDerived),[5..10],
    G4Rank3Words,G4ProbeMarks);

G4ProbeReport := function(label)
    local closure, quotient, series;
    closure := NormalClosure(G4ProbeAmbient, Subgroup(G4ProbeAmbient,G4ProbeRelations));
    quotient := G4ProbeAmbient/closure;
    Print(label,": ",Length(G4ProbeRelations)," distinct relator images, normal-closure order 2^",
          LogInt(Size(closure),2),", quotient order 2^",LogInt(Size(quotient),2),"\n");
    Print("  2-class ",PClassPGroup(quotient),", ordinary class ",NilpotencyClassOfGroup(quotient),"\n");
    series := LowerCentralSeriesOfGroup(quotient);
    Print("  lower central ranks ",List([1..Length(series)-1],i->
          LogInt(Size(series[i])/Size(series[i+1]),2)),"\n");
    return NaturalHomomorphismByNormalSubgroup(G4ProbeAmbient,closure);
end;;
G4ProbeReport("After derived substitutions");

# Include marking conjugates with the previously proved long lift and the
# two fixed-vector involution lifts from the exact first residual module.
G4ProbeLiftWords := [[1,2,1,2,3,1,2,1,3,2,3],
                     [1,2,3,1,2,1,3,1,3,2,3],
                     [1,2,1,3,1,2,1,3]];;
G4ProbeTemplates(Concatenation(G4ProbeMarks,G4ProbeDerived,G4ProbeConjugates),
    [11..14],G4ProbeLiftWords,Concatenation(G4ProbeMarks,G4ProbeDerived));

G4ProbeTighten := G4ProbeReport("After all certified substitutions");;
G4ProbeTightMarks := List(G4ProbeMarks,x->Image(G4ProbeTighten,x));;
G4ProbeTight := Range(G4ProbeTighten);;
G4ProbeT := Comm(Comm(Comm(G4ProbeTightMarks[1],G4ProbeTightMarks[2]),
        G4ProbeTightMarks[3]),G4ProbeTightMarks[4]);;
G4ProbeTVals := List(Combinations([1..4]), inds ->
        Comm(G4ProbeT,G4ProbeT^Product(G4ProbeTightMarks{inds},One(G4ProbeTight))));;
Print("t parity nonzero tests: ",Number(G4ProbeTVals,x->x<>One(G4ProbeTight)),
      "/16, span order 2^",LogInt(Size(Subgroup(G4ProbeTight,G4ProbeTVals)),2),"\n");
if G4ProbeMinimum <> fail then
    Print("Shortest tested nonzero pair product: ",G4ProbeMinimum,
          ", length ",G4ProbeMinLength,"\n");
    Print("Tuple, template and partner: ",G4ProbeMinProof,"\n");
    G4ProbeRelations := Set(List(Arrangements(G4ProbeMarks,4),
        images -> MappedWord(G4ProbeMinimum,G4Marks,images)^4));
    RemoveSet(G4ProbeRelations,G4ProbeId);
    G4ProbeReport("Shortest example S4 orbit");
fi;
