# Extra anchors from exact rank-three involution templates.
Read("local_restrictions.g");;
Read("pquot_rank3_words.g");;
lrTemplateValues:=[];;
# Fix the marked root a; relabel the remaining three marks via the
# ordered triple. Any template may give a genuine involution even if it
# happens to equal the identity in this finite cover.
for lrTriple in Arrangements(lrMarks,3) do
    for lrPattern in G4Rank3Words do
        AddSet(lrTemplateValues,Product(lrTriple{lrPattern},lrOne));
    od;
od;
lrFirstCounts:=ShallowCopy(lrTests);;
for lrValue in lrTemplateValues do
    if lrValue=lrOne then continue; fi;
    lrTempPairs:=[[lrA,lrA^lrValue],[lrA,Comm(lrA,lrValue)]];;
    for lrP in lrTempPairs do
        for lrTail in Combinations(lrMarks,2) do
            lrM:=Concatenation(lrP,lrTail);;
            if not lrM in lrConfigs[1] then lrScan(lrM,1,"rank-three template anchor"); fi;
        od;
    od;
od;
Print("Template values ",Length(lrTemplateValues),
      "; new tests ",lrTests[1]-lrFirstCounts[1],
      "; max order exponent ",lrMaximum[1],"\n");
Print("Nontrivial prohibited layers ",Length(lrRows[1]),
      "; first examples ",lrExamples[1],"\n");
if not IsEmpty(lrRows[1]) then
    lrN:=NormalClosure(G4Refined,Group(Flat(lrRows[1])));;
    Print("Normal closure exponent ",LogInt(Size(lrN),2),"\n");
fi;
