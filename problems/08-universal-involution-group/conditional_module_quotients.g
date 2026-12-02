# Follow each of the eight possible q-module kernels through the full pair-law scan.
if not IsBound(foVModule) then Read("first_obstruction_overlap.g"); fi;
cmCases := [[4,8,16],[4,16],[8,16],[12,16],[4],[16],[20],[]];;
cmCheck := function(vectors)
    local q,a,b,c,tails,relations,mask,word,k,start,result,g,m,module,rank;
    q := Comm(foRightMarks[1],foRightMarks[3]);
    a := foRightMarks[2]; b := foRightMarks[4]; c := foRightMarks[3];
    tails := [Iterated([q,b,a],Comm),Iterated([q,b,c],Comm),Iterated([q,b,c,a],Comm)];
    relations := [];
    for mask in vectors do
        word := One(foRight);
        for k in [1..3] do
            if QuoInt(mask,2^(k+1)) mod 2 = 1 then word := word*tails[k]; fi;
        od;
        Add(relations,word);
    od;
    start := foProject(foRight,foRightMarks,Subgroup(foRight,relations));
    result := foScanGroup(start[1],start[2]);
    g := result[1]; m := result[2]; q := Comm(m[1],m[3]);
    module := NormalClosure(Group(Concatenation([q],m{[2,4,3]})),Group(q));
    rank := LogInt(Size(module),2);
    if not IsElementaryAbelian(module) or Size(g)<2^16 or rank>5-Length(vectors) then
        Error("Case disagrees with a verified module or image bound");
    fi;
    Print("Case ",vectors,"; log orders before and after descent: ",
          LogInt(Size(start[1]),2)," ",LogInt(Size(g),2),
          "; q-module rank ",rank," out of ",5-Length(vectors),"\n");
    return rank;
end;;
cmRanks := List(cmCases,cmCheck);;
