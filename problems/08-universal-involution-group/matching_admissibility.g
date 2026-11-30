# Verify the full involution-pair law in the finite matching-pattern model.
# The ordinary order certificate is a prerequisite.
Read("matching_quotient.g");;
if G4MatchLocalTable=fail or G4MatchTable=fail or
   Size(G4MatchQ)<>Length(G4MatchLocalTable[1])*Length(G4MatchTable[1]) then
    Error("The finite presentation order requires an ordinary certificate");
fi;

G4MatchCheck := function(group)
    local lc, layer, outer, projection, reps, z, q, r, lift, count, i, j, bad;
    lc := LowerCentralSeriesOfGroup(group);
    if Length(lc)<>6 then Error("Expected ordinary class five"); fi;
    layer := lc[4];
    if not ForAll(GeneratorsOfGroup(layer),x->x^4=One(group)) or
       not IsAbelian(layer) then Error("Fourth-power fibre is not exponent four"); fi;
    if not IsElementaryAbelian(lc[5]) then
        Error("Commutator correction is not central elementary abelian");
    fi;
    projection := NaturalHomomorphismByNormalSubgroup(group,layer);
    outer := Range(projection);
    reps := [];
    for q in AsSSortedList(outer) do
        if q^2<>One(outer) then continue; fi;
        lift := PreImagesRepresentative(projection,q);
        for z in AsSSortedList(layer) do
            r := lift*z;
            if r^2=One(group) then Add(reps,r); break; fi;
        od;
    od;
    count := 0;
    for i in [1..Length(reps)] do
        for j in [1..i-1] do
            count := count+1;
            bad := (reps[i]*reps[j])^4;
            if bad<>One(group) then return [count,bad,Length(reps)]; fi;
        od;
    od;
    return [count,fail,Length(reps)];
end;;

G4MatchScan := G4MatchCheck(G4MatchQ);;
Print("Class-five model: ",G4MatchScan[1]," pair tests from ",
      G4MatchScan[3]," liftable fibres\n");
if G4MatchScan[2]<>fail or G4MatchScan[3]<>244 or G4MatchScan[1]<>29646 then
    Error("The expected involution-pair law certificate failed");
fi;
Print("All involution pairs pass.\n");
