Read("central_marked_series.g");;
Read("pquot_rank3_words.g");;
srH:=msMarks{[2,3,4]};;
srTest:=function(w)
    local v,n,k,miss,im9,im10;
    v:=msMarks[1]*Product(srH{w},One(msG));
    n:=NormalClosure(msG,Subgroup(msG,[v])); k:=DerivedSubgroup(n);
    miss:=LogInt(Index(msB,Intersection(msB,k)),2);
    im9:=LogInt(Index(G4RefinedSeries[9],Intersection(G4RefinedSeries[9],k)),2);
    im10:=LogInt(Index(G4RefinedSeries[10],Intersection(G4RefinedSeries[10],k)),2);
    Print("shift ",w," upper log ",LogInt(Index(msG,k),2)," new gap ",miss,
          " ninth/tenth ",[im9-im10,im10],"\n");
    return miss;
end;;
for srW in [[],[1],[1,2,1,2],G4Rank3Words[13],G4Rank3Words[14]] do
    srTest(srW);
od;
