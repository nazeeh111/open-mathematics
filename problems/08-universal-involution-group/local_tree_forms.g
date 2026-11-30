# Export evaluations of all commutator trees through five local leaves
# in the exact adjacent- and disjoint-commuting-pair groups.
Read("matching_adjacent_admissibility.g");;
Read("matching_admissibility.g");;
G4LocalSplitEpi := EpimorphismQuotientSystem(
    PQuotient(G4MatchPresentation,2,8,1024,"combinatorial"));;
G4LocalSplitMarks := List(GeneratorsOfGroup(G4MatchPresentation),
                          x->Image(G4LocalSplitEpi,x));;

# Tree codes are strings with 1,2,3,4 for markings and 0 for a bracket.
# Children are sorted in lexical order. The bracket is symmetric on
# involutions, and every commutator tree evaluates to a square-one word.
G4LocalTreeTable := function(marks, name)
    local ids, levels, w, l, a, b, c, q, x, next, i, label;
    ids := Enumerator(Group(marks));
    levels := [List([1..4],m->[String(m),marks[m]])];
    Print("BEGIN_LOCAL_",name,"\n");
    for w in [2..5] do
        next := [];
        for l in [1..QuoInt(w,2)] do
            for a in levels[l] do
                for b in levels[w-l] do
                    if l=w-l and a[1]>b[1] then continue; fi;
                    c := SortedList([a[1],b[1]]);
                    label := Concatenation(c[1],c[2],"0");
                    x := Comm(a[2],b[2]);
                    Add(next,[label,x]);
                    Print(label," ",Position(ids,x),"\n");
                od;
            od;
        od;
        Add(levels,next);
    od;
    Print("END_LOCAL_",name,"\n");
end;;
G4LocalTreeTable(G4LocalSplitMarks,"disjoint");
G4LocalTreeTable(G4AdjLiteralMarks,"adjacent");
