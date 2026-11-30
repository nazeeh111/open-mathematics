# Exact gamma_5 fibre certificate for selected base involutions in U'.
# gap -q -b -T -c 'Read("fibre5_basis.g"); ForceQuitGap(0);'
Read("fibre5_probe.g");;

# M=gamma_5 is class two, [M,M] is central elementary abelian,
# and W=gamma_6 centralizes M. The map n_r(p)=r^-4*(rp)^4 on M
# is multiplicative: sorting its four translates past the four
# translates of q introduces six copies of the same [p,q].
# Each square-one lift of x*M has offset p in M inverted by x.
# Products of lifted basis offsets are corrected by multiplying the
# W corrections for each pair, and any other lift differs by C_W(x).
G4FibreBasisTest := function(first)
    local x, projection, lower, lowerpc, base, projected, offsets, liftbasis,
          rows, solver, correct, p, i, j, directions, y, value, checks, failures;
    x := G4FibrePartners[first];
    projection := NaturalHomomorphismByNormalSubgroup(G4FibreAmbient,G4FibreW);
    lower := Image(projection,G4FibreSeries[5]);
    if not IsElementaryAbelian(lower) then Error("Expected elementary offset space"); fi;
    lowerpc := Pcgs(lower);
    projected := List(NullspaceMat(G4FibreAction(lowerpc,Image(projection,x))),
        v->G4FibreFromVec(lowerpc,v));
    base := List(projected,p->PreImagesRepresentative(projection,p));
    offsets := G4FibrePrefilter(5,x,base);
    rows := G4FibreAction(G4FibreWpc,x);
    solver := SemiEchelonMatTransformation(rows);
    correct := function(p)
        local solution, lift;
        solution := G4FibreSolve(solver,G4FibreToVec(G4FibreWpc,(x*p)^-2));
        if solution=fail then Error("An offset lacks a square-one lift"); fi;
        lift := p*G4FibreFromVec(G4FibreWpc,solution);
        if (x*lift)^2<>G4FibreOne then Error("Correction did not produce a square-one lift"); fi;
        return lift;
    end;
    liftbasis := List(offsets,correct);
    directions := Concatenation([G4FibreOne],liftbasis,
        List(Combinations([1..Length(liftbasis)],2), ij->
            correct(liftbasis[ij[1]]*liftbasis[ij[2]])),
        List(NullspaceMat(rows),v->G4FibreFromVec(G4FibreWpc,v)));
    checks := 0;
    failures := 0;
    for p in directions do
        if (x*p)^2<>G4FibreOne then Error("Test direction is not an involution"); fi;
        for y in G4FibrePartners do
            checks := checks+1;
            value := (x*p*y)^4;
            if value<>G4FibreOne then
                AddSet(G4FibreDefects,value);
                failures := failures+1;
            fi;
        od;
    od;
    Print("Exact basis test first ",first,", offset rank ",Length(liftbasis),
          ", directions ",Length(directions),", pair checks ",checks,
          ", failures ",failures,"\n");
end;;
if not IsElementaryAbelian(G4FibreSeries[10]) then Error("Expected elementary top term"); fi;
for G4FibreIndex in [1..Length(G4FibrePartners)] do G4FibreBasisTest(G4FibreIndex); od;
G4FibreExactNormal := NormalClosure(G4FibreAmbient,Subgroup(G4FibreAmbient,G4FibreDefects));;
Print("After all basis tests, defects ",Length(G4FibreDefects),
      ", conditional upper 2^",LogInt(Size(G4FibreAmbient/G4FibreExactNormal),2),"\n");
