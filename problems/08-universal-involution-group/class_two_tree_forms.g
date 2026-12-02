# Export ordinary commutator-tree normal forms in the exact class-two-triple model.
Read("class_two_triple.g");;
if not cfScan.complete or not IsEmpty(cfScan.defects) then
    Error("Expected exact admissible class-two-triple model");
fi;
CFTreeTable := function(marks)
    local pc, levels, w, l, a, b, c, x, next, label, exponents;
    pc := Pcgs(Group(marks));
    levels := [List([1..4],m->[String(m),marks[m]])];
    Print("BEGIN_LOCAL_class_two\n");
    for w in [2..6] do
        next := [];
        for l in [1..QuoInt(w,2)] do
            for a in levels[l] do
                for b in levels[w-l] do
                    if l=w-l and a[1]>b[1] then continue; fi;
                    c := SortedList([a[1],b[1]]);
                    label := Concatenation(c[1],c[2],"0");
                    x := Comm(a[2],b[2]);
                    Add(next,[label,x]);
                    exponents := ExponentsOfPcElement(pc,x);
                    Print(label," ",1+Sum([1..Length(pc)],i->exponents[i]*2^(i-1)),"\n");
                od;
            od;
        od;
        Add(levels,next);
    od;
    Print("END_LOCAL_class_two\n");
end;;
CFTreeTable(cfMarks);
