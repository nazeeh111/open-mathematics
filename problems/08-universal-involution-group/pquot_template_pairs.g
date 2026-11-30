# Deterministic, bounded test of pairs of certified rank-three template values.
# The verified pool has 7463 parity-zero values and 623 of each nonzero
# marking parity. All 110000 distinct sampled pairs have fourth power
# one, so this probe leaves the 2^268 upper bound unchanged.
# GAP 4.15.1 and ANUPQ, from this directory:
# gap -q -b -T -c 'Read("pquot_template_pairs.g"); ForceQuitGap(0);'
Read("pquot_refined_upper.g");;
Read("pquot_rank3_words.g");;
G4PairMarks := List(G4RefinedMarks,g->Image(G4RefinedEpi,g));;
G4PairOne := One(G4Refined);;
G4PairPool := Concatenation(G4PairMarks,
    List(Combinations([1..4],2), p->Comm(G4PairMarks[p[1]],G4PairMarks[p[2]])),
    List([1..4],i->G4PairMarks[i]^G4PairMarks[1+(i mod 4)]));;
G4PairColors := [1,2,3,4,0,0,0,0,0,0,1,2,3,4];;
G4PairRows := [];;
for G4PairTuple in Arrangements([1..Length(G4PairPool)],3) do
    for G4PairTemplate in G4Rank3Words do
        G4PairValue := Product(G4PairPool{G4PairTuple{G4PairTemplate}},G4PairOne);
        if G4PairValue=G4PairOne then continue; fi;
        G4PairParity := Filtered([1..4],i->
            Number(G4PairTemplate,j->G4PairColors[G4PairTuple[j]]=i) mod 2=1);
        if Length(G4PairParity)>1 then Error("Unexpected square-one parity"); fi;
        Add(G4PairRows,[G4PairValue,Sum(G4PairParity),G4PairTuple,G4PairTemplate]);
    od;
od;
SortBy(G4PairRows,row->row[1]);
G4PairBuckets := List([0..4], i->[]);;
G4PairDistinct := 0;;
G4PairPrevious := G4PairOne;;
for G4PairRow in G4PairRows do
    if G4PairRow[1]=G4PairPrevious then continue; fi;
    G4PairPrevious := G4PairRow[1];
    G4PairDistinct := G4PairDistinct+1;
    Add(G4PairBuckets[1+G4PairRow[2]],
        [G4PairRow[1],G4PairDistinct,G4PairRow[3],G4PairRow[4]]);
od;
Unbind(G4PairRows);
Print("Distinct nonidentity template images by parity: ",List(G4PairBuckets,Length),"\n");

G4PairSeed := 35029;;
G4PairSample := function(list)
    G4PairSeed := (G4PairSeed*48271) mod 2147483647;
    return list[1+(G4PairSeed mod Length(list))];
end;;
G4PairSeen := [];;
G4PairDefects := [];;
G4PairFirst := fail;;
G4PairSets := [
    [60000, Combinations([2..5],2)],
    [25000, List([2..5],i->[1,i])],
    [15000, List([2..5],i->[i,i])],
    [10000, [[1,1]]]
];;
for G4PairSetting in G4PairSets do
    G4PairDone := 0;
    G4PairFailures := 0;
    while G4PairDone<G4PairSetting[1] do
        G4PairCat := G4PairSample(G4PairSetting[2]);
        G4PairFirstRow := G4PairSample(G4PairBuckets[G4PairCat[1]]);
        G4PairSecondRow := G4PairSample(G4PairBuckets[G4PairCat[2]]);
        if G4PairFirstRow[2]=G4PairSecondRow[2] then continue; fi;
        G4PairKey := (Minimum(G4PairFirstRow[2],G4PairSecondRow[2])-1)*
            G4PairDistinct+Maximum(G4PairFirstRow[2],G4PairSecondRow[2]);
        if G4PairKey in G4PairSeen then continue; fi;
        AddSet(G4PairSeen,G4PairKey);
        G4PairDone := G4PairDone+1;
        G4PairValue := (G4PairFirstRow[1]*G4PairSecondRow[1])^4;
        if G4PairValue<>G4PairOne then
            G4PairFailures := G4PairFailures+1;
            AddSet(G4PairDefects,G4PairValue);
            if G4PairFirst=fail then
                G4PairFirst := [G4PairFirstRow{[3,4]},G4PairSecondRow{[3,4]}];
                Print("First nonzero pair input certificates: ",G4PairFirst,"\n");
            fi;
        fi;
    od;
    Print("Pair tests in stratum ",G4PairSetting[2],": ",G4PairDone,
          ", failures ",G4PairFailures,"\n");
od;
G4PairNormal := NormalClosure(G4Refined, Subgroup(G4Refined,G4PairDefects));;
Print("Distinct defects: ",Length(G4PairDefects),", normal closure 2^",
      LogInt(Size(G4PairNormal),2),", quotient 2^",
      LogInt(Size(G4Refined/G4PairNormal),2),"\n");
