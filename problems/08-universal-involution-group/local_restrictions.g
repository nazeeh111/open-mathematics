# Genuine local commuting patterns in U'. Read with GAP and ANUPQ.
if not IsBound(G4Refined) then Read("pquot_refined_upper.g"); fi;
lrMarks:=List(G4RefinedMarks,x->Image(G4RefinedEpi,x));;
lrOne:=One(G4Refined);;
lrRows:=[[],[]];;
lrConfigs:=[[],[]];;
lrTests:=[0,0];;
lrMaximum:=[0,0];;
lrExamples:=[fail,fail];;
lrOrderDefects:=[0,0];;
lrScan := function(m,kind,label)
    local s,lc,firstBad,value;
    if Length(Set(m))<>4 or lrOne in m then return; fi;
    if Comm(m[1],m[2])<>lrOne or
        (kind=2 and Comm(m[3],m[4])<>lrOne) then
        Error("A proof-certified commuting pair failed in the cover");
    fi;
    AddSet(lrConfigs[kind],m);
    s:=Subgroup(G4Refined,m);
    value:=LogInt(Size(s),2);
    lrMaximum[kind]:=Maximum(lrMaximum[kind],value);
    lrTests[kind]:=lrTests[kind]+1;
    if value>[54,18][kind] then
        lrOrderDefects[kind]:=lrOrderDefects[kind]+1;
    fi;
    lc:=LowerCentralSeriesOfGroup(s);
    firstBad:=[8,6][kind];
    if Length(lc)>firstBad then
        Add(lrRows[kind],GeneratorsOfGroup(lc[firstBad]));
        if lrExamples[kind]=fail then lrExamples[kind]:=[label,value,Length(lc)-1]; fi;
    fi;
end;;

# All entries are marked square-one elements, their conjugates by such an
# element, or commutators of two square-one elements.
lrA:=lrMarks[1];; lrB:=lrMarks[2];; lrC:=lrMarks[3];; lrD:=lrMarks[4];;
lrScan([lrA,Comm(lrA,lrB),lrC,lrD],1,"a [a,b] c d");
lrScan([lrA,lrA^lrB,lrC,lrD^lrB],1,"a a^b c d^b");
lrScan([lrA,lrA^lrB,lrC,lrC^lrD],2,"a a^b c c^d");
lrScan([lrA,Comm(lrA,lrB),lrC,Comm(lrC,lrD)],2,"a [a,b] c [c,d]");

lrMarksPairs:=Combinations([1..4],2);;
lrWitness:=ShallowCopy(lrMarks);;
for lrI in [1..4] do
    for lrJ in [1..4] do
        if lrI<>lrJ then AddSet(lrWitness,lrMarks[lrI]^lrMarks[lrJ]); fi;
    od;
od;
for lrPair in lrMarksPairs do AddSet(lrWitness,Comm(lrMarks[lrPair[1]],lrMarks[lrPair[2]])); od;

# Three commuting pairs inside each genuine marked D8; these suffice
# as the anchors for a bounded search. All other inputs are witnesses.
lrAnchor := [[lrA,lrA^lrB],[lrA,Comm(lrA,lrB)],
             [lrA^lrB,Comm(lrA,lrB)]];;
for lrP in lrAnchor do
    for lrTail in Combinations(lrWitness,2) do lrScan(Concatenation(lrP,lrTail),1,"anchor / mark witnesses"); od;
od;
# Matching cases have both pairs generated inside genuine marked dihedral
# groups. Use every anchor for the second pair, with the first fixed by
# marking symmetry.
lrD8Pairs:=[];;
for lrPair in lrMarksPairs do
    lrX:=lrMarks[lrPair[1]];; lrY:=lrMarks[lrPair[2]];;
    lrZ:=Comm(lrX,lrY);;
    Append(lrD8Pairs,[[lrX,lrX^lrY],[lrY,lrY^lrX],[lrX,lrZ],[lrY,lrZ],
                       [lrX^lrY,lrZ],[lrY^lrX,lrZ]]);
od;
for lrP in lrAnchor do
    for lrTail in lrD8Pairs do lrScan(Concatenation(lrP,lrTail),2,"two marked-dihedral pairs"); od;
od;

Print("Tests ",lrTests,"; max order exponents ",lrMaximum,
      "; order failures (thresholds 54,18) ",lrOrderDefects,"\n");
Print("Nontrivial prohibited layers ",List(lrRows,Length),
      "; first examples ",lrExamples,"\n");
for lrKind in [1,2] do
    if not IsEmpty(lrRows[lrKind]) then
        lrN:=NormalClosure(G4Refined,Group(Flat(lrRows[lrKind])));;
        Print("Kind ",lrKind,", normal closure exponent ",LogInt(Size(lrN),2),"\n");
    fi;
od;
