# Construct genuine fixed words from exact local normal forms.
# GAP + ANUPQ:
# gap -q -b -T -K 768m -c 'Read("fixed_word_lifts.g"); ForceQuitGap(0);'
Read("matching_adjacent_admissibility.g");;
FLM := G4Refined;;
FLMarks := List(G4RefinedMarks,x->Image(G4RefinedEpi,x));;
FLId := One(FLM);;
FLF := Subgroup(FLM,FLMarks{[1,2,3]});;
FLK := NormalClosure(FLM,Subgroup(FLM,[FLMarks[4]]));;
if Size(FLF)<>2^11 then Error("Expected exact rank three"); fi;
FLAdj := G4AdjAdmissibleCandidate;;
FLAdjMarks := G4AdjLiteralMarks;;
if Size(FLAdj)<>2^18 then Error("Expected exact adjacent pattern"); fi;

# Every target is a specific element of an exact finite pattern group.
# Breadth-first search gives its ordinary word in the marked generators.
FLWords := function(group,marks,targets)
    local enum, root, indices, left, parent, edge, queue, value, vid, w, pos, i;
    enum := Enumerator(group);
    root := Position(enum,One(group));
    indices := List(targets,x->Position(enum,x));
    left := Set(indices);
    RemoveSet(left,root);
    parent := []; edge := [];
    parent[root] := root;
    queue := [One(group)];
    for value in queue do
        if IsEmpty(left) then break; fi;
        vid := Position(enum,value);
        for i in [1..Length(marks)] do
            w := value*marks[i];
            pos := Position(enum,w);
            if not IsBound(parent[pos]) then
                parent[pos] := vid; edge[pos] := i;
                Add(queue,w);
                RemoveSet(left,pos);
            fi;
        od;
    od;
    if not IsEmpty(left) then Error("Marked BFS did not reach its targets"); fi;
    return List(indices,function(x)
        local word;
        word := [];
        while x<>root do Add(word,edge[x]); x := parent[x]; od;
        return Reversed(word);
    end);
end;;

FLTripleN := NormalClosure(FLF,Subgroup(FLF,[FLMarks[3]]));;
FLTripleC := Intersection(FLTripleN,Centralizer(FLF,Subgroup(FLF,FLMarks{[1,2]})));;
FLTripleTs := Filtered(Elements(FLTripleC),x->x<>One(FLF) and x^2=One(FLF));;
FLTripleWords := FLWords(FLF,FLMarks{[1,2,3]},FLTripleTs);;
FLAdjN := NormalClosure(FLAdj,Subgroup(FLAdj,[FLAdjMarks[1]]));;
FLAdjC := Intersection(FLAdjN,Centre(FLAdj));;
FLAdjTs := Filtered(Elements(FLAdjC),x->x<>One(FLAdj) and x^2=One(FLAdj));;
FLAdjWords := FLWords(FLAdj,FLAdjMarks,FLAdjTs);;
Print("Exact local candidates: ",Length(FLTripleWords)," rank-three t words, ",
      Length(FLAdjWords)," central adjacent pattern words\n");

FLSection := Subgroup(FLM,[]);;
FLVerified := 0;;
FLAdd := function(x, certificate)
    if x^2<>FLId or not x in FLK or not ForAll(FLMarks{[1,2,3]},a->Comm(x,a)=FLId) then
        Error("A certified ordinary fixed word failed its image check");
    fi;
    FLVerified := FLVerified+1;
    if not x in FLSection then
        FLSection := ClosureGroup(FLSection,x);
        Print("New independent fixed lift, rank ",LogInt(Size(FLSection),2),
              "; word certificate ",certificate,"\n");
    fi;
end;;
FLLeft := function(seq)
    local x,y;
    x := seq[1];
    for y in seq{[2..Length(seq)]} do x := Comm(x,y); od;
    return x;
end;;

# Nested simple commutators are a subset of the ordinary fixed words.
# t itself is a simple rank-three word proved fixed by its first two
# marks. The outer fivefold commutator is central in the adjacent
# pattern group. With one occurrence of t, it remains left-normed
# in the original marks.
FLFoundSimple := [];;
for FLPair in Combinations([1..3],2) do
    FLOther := Difference([1..3],FLPair)[1];
    for FLWeight in [2..4] do
        for FLIn in Tuples([1..3],FLWeight) do
            if not 3 in FLIn or ForAny([2..FLWeight],i->FLIn[i]=FLIn[i-1]) then continue; fi;
            FLt := FLLeft(FLMarks{FLIn});
            if not FLt in FLTripleTs then continue; fi;
            FLSubIn := Concatenation(FLPair,[4]);
            FLt := FLLeft(FLMarks{FLSubIn{FLIn}});
            FLOutMarks := Concatenation(FLMarks{FLPair},[FLMarks[FLOther]]);
            for FLOut in Tuples([1..3],4) do
                FLvalue := FLLeft(Concatenation([FLt],FLOutMarks{FLOut}));
                FLAdd(FLvalue,["simple",Concatenation(FLSubIn{FLIn},
                    Concatenation(FLPair,[FLOther]){FLOut})]);
            od;
        od;
    od;
od;
Print("Simple fixed lifts span rank ",LogInt(Size(FLSection),2),
      " after ",FLVerified," tests\n");

# Entire square-one centre of the adjacent group inside the t-deletion
# kernel, instantiated on [t,a,b,c]. These are ordinary word proofs,
# independent of any equality detected in M.
for FLPair in Combinations([1..3],2) do
    FLOther := Difference([1..3],FLPair)[1];
    FLSubIn := Concatenation(FLPair,[4]);
    for FLw in FLTripleWords do
        FLt := Product(FLMarks{FLSubIn{FLw}},FLId);
        FLSubOut := Concatenation([FLt],FLMarks{FLPair},[FLMarks[FLOther]]);
        for FLv in FLAdjWords do
            FLAdd(Product(FLSubOut{FLv},FLId),["pattern",FLSubIn,FLw,FLv]);
        od;
    od;
od;
if not IsElementaryAbelian(FLSection) then Error("Unexpected fixed image structure"); fi;
FLProduct := ClosureGroup(FLF,FLSection);;
if Size(FLProduct)<>Size(FLF)*Size(FLSection) then Error("Expected the direct product"); fi;
Print("Genuine fixed-image rank ",LogInt(Size(FLSection),2),
      ", direct-product section order 2^",LogInt(Size(FLProduct),2),
      ", total certified tests ",FLVerified,"\n");
