# Probe the refined upper cover with higher-weight certified substitutions.
# gap -q -b -T -c 'Read("pquot_refined_probe.g"); ForceQuitGap(0);'
Read("pquot_refined_upper.g");;
Read("pquot_rank3_words.g");;
G4AuxMark := List(G4RefinedMarks,x->Image(G4RefinedEpi,x));;
G4AuxId := One(G4Refined);;
G4AuxRows := [];;
G4AuxFirst := fail;;
G4AuxRecord := function(value, reason)
    if value=G4AuxId then return false; fi;
    AddSet(G4AuxRows,value);
    if G4AuxFirst=fail then
        G4AuxFirst := reason;
        Print("First extra genuine relator: ",reason,"\n");
    fi;
    return true;
end;;
G4AuxPairs := List(Combinations([1..4],2),p->Comm(G4AuxMark[p[1]],G4AuxMark[p[2]]));;
G4AuxThree := Comm(Comm(G4AuxMark[1],G4AuxMark[2]),G4AuxMark[3]);;
G4AuxFour := Comm(G4AuxThree,G4AuxMark[4]);;
G4AuxBasic := Concatenation(G4AuxMark,G4AuxPairs);;

G4AuxAgainst := function(heavy, conjugate)
    local pool, tuple, word, w, h, q, squares, failures, checks, bag, i, j, k;
    pool := Concatenation(G4AuxBasic,[heavy]);
    squares := 0; failures := 0; checks := 0; bag := [];
    for tuple in Arrangements([1..11],3) do
        if not 11 in tuple then continue; fi;
        for word in G4Rank3Words do
            w := Product(pool{tuple{word}},G4AuxId);
            if w in bag then continue; fi;
            AddSet(bag,w);
            if G4AuxRecord(w^2,["square",tuple,word]) then squares := squares+1; fi;
            for j in [1..Length(G4AuxBasic)] do
                checks := checks+1;
                if G4AuxRecord((w*G4AuxBasic[j])^4,["pair",tuple,word,j]) then
                    failures := failures+1;
                fi;
            od;
            if conjugate then
                for i in [1..4] do
                    h := w^G4AuxMark[i];
                    for j in [1..4] do
                        checks := checks+1;
                        if G4AuxRecord((h*G4AuxMark[j])^4,["conjugated pair",tuple,word,i,j]) then
                            failures := failures+1;
                        fi;
                    od;
                od;
            fi;
        od;
    od;
    Print("Higher-weight phase: ",Length(bag)," template values, ",squares,
          " bad squares, ",failures," bad pairs in ",checks," checks\n");
end;;
G4AuxAgainst(G4AuxThree,true);
G4AuxAgainst(G4AuxFour,true);
G4AuxNormal := NormalClosure(G4Refined, Subgroup(G4Refined,G4AuxRows));;
Print("Extra lifted relations in U': ",Length(G4AuxRows),", kernel order 2^",
      LogInt(Size(G4AuxNormal),2),", quotient order 2^",
      LogInt(Size(G4Refined/G4AuxNormal),2),"\n");
