# Upper presentation for four involutions with [a,b]=[c,d]=1.
# GAP: gap -q -b -T -c 'Read("matching_quotient.g"); ForceQuitGap(0);'
# Optional settings: G4MatchStrength (0,1,2), G4MatchCosetCap, G4MatchTC.
if not IsBound(G4MatchStrength) then G4MatchStrength := 1; fi;
if not IsBound(G4MatchClass) then G4MatchClass := 8; fi;
if not IsBound(G4MatchTC) then G4MatchTC := true; fi;
if not IsBound(G4MatchCosetCap) then G4MatchCosetCap := 100000; fi;
G4MatchF := FreeGroup("a","b","c","d");;
G4MatchMarks := GeneratorsOfGroup(G4MatchF);;
G4MatchId := One(G4MatchF);;
G4MatchA := [G4MatchMarks[1],G4MatchMarks[2],G4MatchMarks[1]*G4MatchMarks[2]];;
G4MatchB := [G4MatchMarks[3],G4MatchMarks[4],G4MatchMarks[3]*G4MatchMarks[4]];;
G4MatchBase := Concatenation(G4MatchA,G4MatchB);;
G4MatchRels := Set(Concatenation(List(G4MatchMarks,x->x^2),
    [Comm(G4MatchA[1],G4MatchA[2]),Comm(G4MatchB[1],G4MatchB[2])]));;

# Reduce modulo the free product of the two Klein groups.
G4MatchNormal := function(w)
    local j,side,stack,items;
    stack := [];
    for j in LetterRepAssocWord(w) do
        j := AbsInt(j);
        side := QuoInt(j-1,2);
        if not IsEmpty(stack) and stack[Length(stack)][1]=side then
            items := stack[Length(stack)][2];
            if j in items then RemoveSet(items,j); else AddSet(items,j); fi;
            if IsEmpty(items) then Remove(stack); fi;
        else
            Add(stack,[side,[j]]);
        fi;
    od;
    return Product(List(Flat(List(stack,r->r[2])),i->G4MatchMarks[i]),G4MatchId);
end;;
G4MatchRel := function(w)
    local n;
    n := G4MatchNormal(w);
    if n<>G4MatchId then AddSet(G4MatchRels,n); fi;
end;;

G4MatchCross := [];;
for G4Matchu in G4MatchA do
    for G4Matchv in G4MatchB do
        G4MatchRel((G4Matchu*G4Matchv)^4);
        G4Matchp := G4MatchNormal(Comm(G4Matchu,G4Matchv));
        AddSet(G4MatchCross,G4Matchp);
        G4MatchRel(G4Matchp^2);
    od;
od;

# Row/column law: [x,uv]=[x,v][x,u]^v is an involution when
# u,v commute. [x,v] commutes with v, so [[x,u],[x,v]]=1.
for G4MatchSides in [[G4MatchA,G4MatchB],[G4MatchB,G4MatchA]] do
    for G4Matchx in G4MatchSides[1] do
        for G4Matchuv in Combinations(G4MatchSides[2],2) do
            G4MatchRel(Comm(Comm(G4Matchx,G4Matchuv[1]),Comm(G4Matchx,G4Matchuv[2])));
        od;
    od;
od;

G4MatchWitness := Set(Concatenation(G4MatchBase,G4MatchCross));;
if G4MatchStrength>=1 then
    for G4Matchx in G4MatchBase do
        for G4Matchy in G4MatchBase do
            AddSet(G4MatchWitness,G4MatchNormal(G4Matchx^G4Matchy));
        od;
    od;
fi;
for G4MatchPair in Combinations(G4MatchWitness,2) do
    G4MatchRel((G4MatchPair[1]*G4MatchPair[2])^4);
od;
for G4Matchx in G4MatchWitness do G4MatchRel(G4Matchx^2); od;

if G4MatchStrength>=2 then
    # A genuine rank-three involution word on every square-one triple.
    G4MatchLift := [1,2,1,2,3,1,2,1,3,2,3];;
    for G4MatchTriple in Arrangements(G4MatchBase,3) do
        G4Matchw := G4MatchNormal(Product(G4MatchTriple{G4MatchLift},G4MatchId));
        G4MatchRel(G4Matchw^2);
        for G4Matchx in G4MatchBase do G4MatchRel((G4Matchx*G4Matchw)^4); od;
    od;
fi;

G4MatchPresentation := G4MatchF/G4MatchRels;;
Print("Matching presentation: ",Length(G4MatchRels)," relators; strength ",
      G4MatchStrength,"\n");
SetInfoLevel(InfoQuotientSystem,1);
G4MatchQ := Image(EpimorphismQuotientSystem(
    PQuotient(G4MatchPresentation,2,G4MatchClass,1024,"combinatorial")));;
Print("Matching p-quotient order 2^",LogInt(Size(G4MatchQ),2),
      ", 2-class ",PClassPGroup(G4MatchQ),"\n");
if G4MatchTC then
    # Local finite coset table from the actual retained relations.
    G4MatchLocal := Filtered(G4MatchRels,w->
        ForAll(LetterRepAssocWord(w),i->AbsInt(i)<4));;
    G4MatchLocalTable := CosetTableFromGensAndRels(G4MatchMarks{[1,2,3]},
        G4MatchLocal,[]:max:=4096,silent:=true);;
    if G4MatchLocalTable=fail then
        Print("The local triple table did not finish.\n");
    else
        Print("Local triple upper order: ",Length(G4MatchLocalTable[1]),"\n");
        G4MatchTable := CosetTableFromGensAndRels(G4MatchMarks,G4MatchRels,
            G4MatchMarks{[1,2,3]}:max:=G4MatchCosetCap,silent:=true);;
        if G4MatchTable=fail then
            Print("Ordinary coset table exhausted the ",G4MatchCosetCap," cap.\n");
        else
            Print("Ordinary index over the local triple: ",Length(G4MatchTable[1]),
              ", ordinary group order at most ",
              Length(G4MatchTable[1])*Length(G4MatchLocalTable[1]),"\n");
        fi;
    fi;
fi;
