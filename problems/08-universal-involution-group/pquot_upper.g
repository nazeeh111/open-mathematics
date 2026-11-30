# Finite presentations of genuine rank-four relators for bounded p-quotients.
#
# Reproduction: GAP 4.15.1 with ANUPQ package 3.3.2 (pq executable 1.9).
# An isolated copy of the ANUPQ source was built by:
#   ./configure --with-gaproot=/absolute/path/to/gap-4.15.1
#   make -j3
# Put the compiled package under pkg/anupq of an isolated GAP root. Run
# from this script's directory, with the default-strength finite presentation:
#   /path/to/gap -l '/isolated/root;' -q -b -T -c 'G4Method:="anupq";; G4Class:=13;; G4ExpectedLogOrder:=280;; G4TestV2:=true;; Read("pquot_upper.g"); ForceQuitGap(0);'
#
# Expected: 253 square-one witnesses and 31,728 relators. ANUPQ reports
# cumulative lower exponent-2 class orders with exponents
#   4, 10, 18, 36, 60, 104, 164, 224, 268, 280
# and "Group completed. Lower exponent-2 central class = 10, Order = 2^280".
# The bound requested is 13, so this termination is an exhausted next
# layer rather than a stop at the supplied class bound.
#
# All finite relators are true in G4. Marks and their conjugates are
# involutions. When both operands are square-one, their commutator equals
# the square of their product and is again square-one by the all-pair
# law. This justifies the recursively constructed witness squares and
# every fourth power of a pair product. The specific lifted word, and
# the optional rank-three templates, are square-one in the exact G3
# model and hence under every triple substitution. Replacing negative
# marking letters by positive ones in G4Normalize is valid since the
# marked generators are involutions.
#
# Interpretation: the presented group maps onto G4. Its 2-class-13
# quotient therefore maps onto G4/gamma_14(G4), because gamma_i(G4)
# agrees with the lower exponent-2 central series by gamma_i(G4)^2
# contained in gamma_(2i)(G4). The computed quotient has ordinary class
# at most its 2-class 10, hence gamma_11(G4)=gamma_12(G4)=gamma_14(G4).
# Every finite image is nilpotent: the marked involutions are left
# 3-Engel elements and lie in the Fitting subgroup by Baer's theorem.
# Their images therefore kill the stable lower central term. As
# G4/gamma_11(G4) is a finite quotient, gamma_11(G4) is exactly the
# finite residual and 2^280 bounds the order of its maximal finite image.
# The calculation leaves open whether the stable term itself is trivial.
#
# With G4TestV2 enabled, the marked quotient also verifies 0 nonzero
# values among the 16-by-16 parity substitutions for
#   v1=[a,a^g], v2=[v1,v1^h].
# In G4, v1=[a,g]^2 and v2=[v1,h]^2 up to an immaterial inverse.
# The class-four value of v1 depends only on g modulo gamma_2; the
# class-five value of [v1,h] depends only on that value and h modulo
# gamma_2. For x in gamma_r and t in gamma_(r+1), (xt)^2=x^2 modulo
# gamma_(2r+1) by the commutator weight and gamma_(r+1)^2 in
# gamma_(2r+2). Thus class-ten v2 depends only on the two parities.
# The zero tests show J2 is contained in gamma_11=Delta. As J2 contains
# J3=Delta from the residual word law, J2=Delta.
SetUserPreference("SaveAndRestoreHistory", false);
if not IsBound(G4Class) then G4Class := 6; fi;
if not IsBound(G4Strength) then G4Strength := 1; fi;
if not IsBound(G4Method) then G4Method := "builtin"; fi;
if not IsBound(G4Rounds) then G4Rounds := 2; fi;
if not IsBound(G4ExtraLifts) then G4ExtraLifts := false; fi;
if not IsBound(G4TestV2) then G4TestV2 := false; fi;
if not IsBound(G4CentralRanks) then G4CentralRanks := G4Class <= 6; fi;

G4F := FreeGroup("a", "b", "c", "d");;
G4Marks := GeneratorsOfGroup(G4F);;
G4Rel := Set(List(G4Marks, a -> a^2));;

# Relators of the base free product are already included. An alternating
# positive word is therefore enough for each of these conjugation prefixes.
G4Words := function(max)
    local result, previous, next, w, i, j;
    previous := [[]];
    result := ShallowCopy(previous);
    for i in [1..max] do
        next := [];
        for w in previous do
            for j in [1..4] do
                if Length(w)=0 or w[Length(w)]<>j then
                    Add(next, Concatenation(w,[j]));
                fi;
            od;
        od;
        Append(result, next);
        previous := next;
    od;
    return List(result, w -> Product(List(w, j -> G4Marks[j]), One(G4F)));
end;;

G4Pair := function(a,b)
    if a<>b then
        AddSet(G4Rel, (a*b)^4);
    fi;
end;;

G4Words1 := G4Words(G4Strength);;
G4Words2 := G4Words(G4Strength+1);;
G4Basic := List(Combinations(G4Marks,2), p -> Comm(p[1],p[2]));;
for G4a in G4Marks do
    for G4b in G4Marks do
        for G4w in G4Words2 do
            G4Pair(G4a, G4b^G4w);
        od;
    od;
od;
for G4b in G4Basic do
    AddSet(G4Rel, G4b^2);
    for G4w in G4Words1 do
        for G4a in G4Marks do
            G4Pair(G4a, G4b^G4w);
        od;
        for G4a in G4Basic do
            G4Pair(G4a, G4b^G4w);
        od;
    od;
od;
for G4b in G4Basic do
    for G4a in G4Marks do
        for G4w in G4Words1 do
            G4c := Comm(G4b, G4a^G4w);
            if G4c <> One(G4F) then
                AddSet(G4Rel, G4c^2);
                for G4x in G4Marks do
                    G4Pair(G4x,G4c);
                od;
            fi;
        od;
    od;
od;

# A direct version of the two-stage witness construction. Every weight
# is a lower bound on the ambient lower-central weight of its witness.
G4Normalize := function(word)
    local letters, j;
    letters := [];
    for j in LetterRepAssocWord(word) do
        j := AbsInt(j);
        if Length(letters)>0 and letters[Length(letters)]=j then
            Remove(letters);
        else
            Add(letters,j);
        fi;
    od;
    return Product(List(letters,j->G4Marks[j]),One(G4F));
end;;

G4AddWitness := function(list, word, weight)
    local w, p;
    w := G4Normalize(word);
    if w=One(G4F) then return; fi;
    p := PositionProperty(list,row->row[1]=w);
    if p=fail then
        Add(list,[w,weight]);
    else
        list[p][2] := Maximum(weight,list[p][2]);
    fi;
end;;

G4Witnesses := List(G4Marks, a->[a,1]);;
G4Earlier := [];;
for G4Stage in [0..G4Rounds] do
    G4Next := List(G4Witnesses, ShallowCopy);
    for G4x in G4Witnesses do
        AddSet(G4Rel,G4x[1]^2);
        if G4Stage<G4Rounds then
            for G4a in G4Marks do
                G4AddWitness(G4Next,G4x[1]^G4a,G4x[2]);
            od;
        fi;
    od;
    for G4p in Combinations(G4Witnesses,2) do
        G4x := G4p[1]; G4y := G4p[2];
        if G4x[1] in G4Earlier and G4y[1] in G4Earlier then continue; fi;
        G4weight := G4x[2]+G4y[2];
        if 2*G4weight <= G4Class then
            G4Pair(G4x[1],G4y[1]);
        fi;
        if G4Stage<G4Rounds and G4weight+1 <= QuoInt(G4Class,2) then
            G4AddWitness(G4Next,Comm(G4x[1],G4y[1]),G4weight);
        fi;
    od;
    G4Earlier := List(G4Witnesses, row -> row[1]);
    G4Witnesses := G4Next;
od;
Print("Final square-one witnesses: ",Length(G4Witnesses),"\n");

# The second product uses the verified rank-three square-one word
# 12123121323. Apply every relabeling to this genuine pair relator.
for G4p in Arrangements(G4Marks,4) do
    G4w := Product(List([2,3,2,3,4,2,3,2,4,3,4], i -> G4p[i]));
    AddSet(G4Rel, G4w^2);
    G4Pair(G4p[1], G4w);
od;

if G4ExtraLifts then
    Read("pquot_rank3_words.g");
    for G4p in Arrangements(G4Marks,3) do
        for G4template in G4Rank3Words do
            G4w := Product(List(G4template, i -> G4p[i]));
            AddSet(G4Rel, G4w^2);
            for G4a in G4Marks do
                G4Pair(G4a,G4w);
            od;
        od;
    od;
fi;

G4Presentation := G4F/G4Rel;;
Print("Relators: ",Length(G4Rel),", backend: ",G4Method,
      ", 2-class bound: ",G4Class,"\n");
if G4Method="builtin" then
    SetInfoLevel(InfoQuotientSystem,1);
    G4Epi := EpimorphismQuotientSystem(
        PQuotient(G4Presentation,2,G4Class,2048,"combinatorial"));;
    G4Q := Image(G4Epi);;
elif G4Method="nq" then
    if LoadPackage("nq") <> true then Error("NQ unavailable"); fi;
    G4Q := NilpotentQuotient(G4Presentation,G4Class);;
elif G4Method="anupq" then
    if LoadPackage("anupq") <> true then Error("ANUPQ unavailable"); fi;
    G4Epi := PqEpimorphism(G4Presentation : Prime:=2, ClassBound:=G4Class, OutputLevel:=1);;
    G4Q := Image(G4Epi);;
else
    Error("Unknown quotient backend");
fi;
if IsFinite(G4Q) then
    G4LogOrder := LogInt(Size(G4Q),2);;
    Print("Order: 2^",G4LogOrder," (",Size(G4Q),")\n");
    if IsBound(G4ExpectedLogOrder) and G4LogOrder<>G4ExpectedLogOrder then
        Error("Unexpected quotient order");
    fi;
else
    Print("The nilpotent quotient is infinite.\n");
fi;
if G4CentralRanks then
    G4Series := LowerCentralSeriesOfGroup(G4Q);;
    Print("Lower central factor ranks: ",
        List([1..Length(G4Series)-1], i ->
          LogInt(Size(G4Series[i])/Size(G4Series[i+1]),2)), "\n");
fi;

if G4TestV2 then
    if not IsBound(G4Epi) then Error("A marking epimorphism is required"); fi;
    G4Images := List(GeneratorsOfGroup(G4Presentation), a->Image(G4Epi,a));;
    G4Parity := List(Combinations(G4Images), subset -> Product(subset,One(G4Q)));;
    G4a := G4Images[1];;
    G4Count := 0;;
    G4Defects := [];;
    for G4g in G4Parity do
        G4v := Comm(G4a,G4a^G4g);
        for G4h in G4Parity do
            G4t := Comm(G4v,G4v^G4h);
            if G4t<>One(G4Q) then
                G4Count := G4Count+1;
                AddSet(G4Defects,G4t);
            fi;
        od;
    od;
    Print("Nonzero v2 parity tests: ",G4Count,"/",Length(G4Parity)^2,"\n");
    Print("Distinct nonidentity v2 values: ",Length(G4Defects),"\n");
    if G4Class=13 and not G4ExtraLifts and
       IsBound(G4ExpectedLogOrder) and G4ExpectedLogOrder=280 and
       (Length(G4Parity)<>16 or G4Count<>0) then
        Error("Unexpected v2 parity certificate");
    fi;
    if Length(G4Defects)>0 then
        Print("Order of subgroup spanned by v2 values: 2^",
            LogInt(Size(Group(G4Defects)),2),"\n");
        Print("v2 values centralize all markings: ",
            ForAll(G4Defects, v->ForAll(G4Images,a->Comm(v,a)=One(G4Q))),"\n");
    fi;
fi;
