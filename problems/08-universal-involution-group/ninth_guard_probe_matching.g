# Test exact four-source matching and adjacent involution templates in U'.
# GAP + ANUPQ:
# gap -q -b -T -K 768m -c 'Read("ninth_guard_probe_matching.g"); ForceQuitGap(0);'
Read("matching_adjacent_admissibility.g");;
Read("pquot_rank3_words.g");;
G4FourId := One(G4Refined);;
G4FourMarks := List(G4RefinedMarks,x->Image(G4RefinedEpi,x));;
G4FourPairs := Combinations([1..4],2);;
G4FourInputs := Concatenation(G4FourMarks,
    List(G4FourPairs,p->Comm(G4FourMarks[p[1]],G4FourMarks[p[2]])));;
G4FourLeaves := Concatenation(List([1..4],i->[i]),G4FourPairs);;

Read("matching_admissibility.g");;
G4FourMatchEpi := EpimorphismQuotientSystem(
    PQuotient(G4MatchPresentation,2,8,1024,"combinatorial"));;
G4FourMatch := Range(G4FourMatchEpi);;
if Size(G4FourMatch)<>2^18 then Error("Expected the exact matching group"); fi;
G4FourMatchMarks := List(GeneratorsOfGroup(G4MatchPresentation),x->Image(G4FourMatchEpi,x));;

# One actual square-one word for each liftable gamma_4 fibre, in each
# exact pattern group. Each word remains square-one under any marked
# substitution verifying that commutation pattern in G4.
G4FourTemplates := function(group,marks)
    local layer, projection, outer, q, x,w,set, answer, enum, id, root,
          parent, edge, queue, target, outstanding, v, vnum, next, nextnum, i, path;
    layer := LowerCentralSeriesOfGroup(group)[4];
    projection := NaturalHomomorphismByNormalSubgroup(group,layer);
    outer := Range(projection);
    set := AsSSortedList(layer);
    answer := [];
    for q in AsSSortedList(outer) do
        if q^2<>One(outer) then continue; fi;
        x := PreImagesRepresentative(projection,q);
        for w in set do
            if (x*w)^2=One(group) then
                Add(answer,x*w);
                break;
            fi;
        od;
    od;
    # Marked words by a finite BFS in the small exact group, without
    # asking GAP for preimages in a large finitely presented cover.
    enum := Enumerator(group);
    id := One(group);
    root := Position(enum,id);
    target := List(answer,x->Position(enum,x));
    outstanding := Set(target);
    RemoveSet(outstanding,root);
    parent := []; edge := [];
    parent[root] := root;
    queue := [id];
    for v in queue do
        if IsEmpty(outstanding) then break; fi;
        vnum := Position(enum,v);
        for i in [1..4] do
            next := v*marks[i];
            nextnum := Position(enum,next);
            if not IsBound(parent[nextnum]) then
                parent[nextnum] := vnum;
                edge[nextnum] := i;
                Add(queue,next);
                RemoveSet(outstanding,nextnum);
            fi;
        od;
    od;
    if not IsEmpty(outstanding) then Error("Missing marked source words"); fi;
    return List(target,function(x)
        local path;
        path := [];
        while x<>root do
            Add(path,edge[x]);
            x := parent[x];
        od;
        return Reversed(path);
    end);
end;;
G4FourMatchingWords := G4FourTemplates(G4FourMatch,G4FourMatchMarks);;
G4FourAdjacentWords := G4FourTemplates(G4AdjAdmissibleCandidate,G4AdjLiteralMarks);;
Print("Matching and adjacent source involution fibres: ",
      [Length(G4FourMatchingWords),Length(G4FourAdjacentWords)],"\n");

G4FourEdge := function(a,b)
    if a>b then return G4FourEdge(b,a); fi;
    return a<=4 and b>4 and a in G4FourLeaves[b];
end;;
G4FourChoice := function(adjacent)
    local result, source, input;
    result := [];
    for source in Combinations([1..10],4) do
        if Length(Union(G4FourLeaves{source}))<>4 then continue; fi;
        for input in Arrangements(source,4) do
            if G4FourEdge(input[1],input[2]) and
               ((adjacent and G4FourEdge(input[1],input[3])) or
                (not adjacent and G4FourEdge(input[3],input[4]))) then
                Add(result,input); break;
            fi;
        od;
    od;
    if Length(result)>24 then return result{[1..24]}; fi;
    return result;
end;;
G4FourRank3Partners := [];;
for G4FourTriple in Combinations([1..4],3) do
    for G4FourTemplate in [[1,2,1,2,3,1,2,1,3,2,3],
                            [1,2,3,1,2,1,3,1,3,2,3]] do
        Add(G4FourRank3Partners,[Product(G4FourMarks{G4FourTriple{G4FourTemplate}},G4FourId),
                                 G4FourTriple{G4FourTemplate}]);
    od;
od;
G4FourPartners := Concatenation(List([1..4],i->[G4FourMarks[i],[i]]),G4FourRank3Partners);;
G4FourRows := [];;
G4FourFirst := fail;;
G4FourProbe := function(adjacent,words)
    local sources, s, tuple, invs, word, x, found, pairs, defects, after, y, value, c;
    sources := G4FourChoice(adjacent);
    pairs := 0; defects := 0; invs := [];
    for s in sources do
        tuple := G4FourInputs{s};
        c := First([1..4],i->not i in s);
        for word in words do
            x := Product(List(word,i->tuple[AbsInt(i)]^SignInt(i)),G4FourId);
            if x in invs then continue; fi;
            AddSet(invs,x);
            for after in [false,true] do
                if after then x := x^G4FourMarks[c]; fi;
                for y in G4FourPartners do
                    value := (x*y[1])^4;
                    pairs := pairs+1;
                    if value<>G4FourId then
                        AddSet(G4FourRows,value);
                        defects := defects+1;
                        if G4FourFirst=fail then
                            G4FourFirst := [adjacent,s,word,after,c,y[2],value in G4RefinedSeries[10]];
                            Print("First genuine failure (adjacent, substitution, signed template, conjugated, conjugator, partner, in gamma10): ",G4FourFirst,"\n");
                        fi;
                    fi;
                od;
            od;
        od;
    od;
    Print("Adjacent? ",adjacent,", source choices ",Length(sources),
          ", distinct images ",Length(invs),", tests ",pairs,", failures ",defects,"\n");
end;;
G4FourProbe(false,G4FourMatchingWords);
G4FourProbe(true,G4FourAdjacentWords);
G4FourKernel := NormalClosure(G4Refined,Subgroup(G4Refined,G4FourRows));;
Print("New certified relator images: ",Length(G4FourRows),"; quotient 2^",
      LogInt(Size(G4Refined/G4FourKernel),2),"\n");
