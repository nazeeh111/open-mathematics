# Exact relaxed-prefix check for square-one pairs in gamma_2(U').
# gap -q -b -T -c 'Read("class10_derived_probe.g"); ForceQuitGap(0);'
Read("pquot_refined_upper.g");;
C10DG := G4Refined;;
C10DS := G4RefinedSeries;;
C10DId := One(C10DG);;
if not IsElementaryAbelian(C10DS[6]) then Error("Expected elementary gamma_6"); fi;
for C10DLayer in [2..4] do
    if not ForAll(Pcgs(C10DS[C10DLayer]),x->x^2 in C10DS[2*C10DLayer]) then
        Error("Unexpected square in an early weight layer");
    fi;
od;

C10DBasis := function(i)
    local pc, rank;
    pc := Pcgs(C10DS[i]);
    rank := LogInt(Size(C10DS[i])/Size(C10DS[i+1]),2);
    if not ForAll(pc{[rank+1..Length(pc)]},x->x in C10DS[i+1]) then
        Error("Expected a lower-central pc basis");
    fi;
    return pc{[1..rank]};
end;;
C10D2 := C10DBasis(2);;
C10D3 := C10DBasis(3);;
C10D4 := C10DBasis(4);;
if List([C10D2,C10D3,C10D4],Length)<>[6,8,18] then Error("Unexpected layers"); fi;
C10DE6 := NaturalHomomorphismByNormalSubgroup(C10DG,C10DS[6]);;
C10DE7 := NaturalHomomorphismByNormalSubgroup(C10DG,C10DS[7]);;
C10DPC5 := Pcgs(Image(C10DE6,C10DS[5]));;
C10DPC6 := Pcgs(Image(C10DE7,C10DS[6]));;
C10DVec := function(pc,x)
    return List(ExponentsOfPcElement(pc,x),e->e*One(GF(2)));
end;;
C10DMul := function(basis,vec)
    return Product(basis{PositionsProperty(vec,v->v<>Zero(GF(2)))},C10DId);
end;;
C10DProducts := function(basis)
    local list,x;
    list := [C10DId];
    for x in basis do Append(list,List(list,y->y*x)); od;
    return list;
end;;

# Each affine correction is in the layer immediately after the given
# prefix. Its square and pairwise corrections vanish in this truncation.
C10DAffine := function(a,basis,epi,pc,target)
    local rows, sol, directions;
    if not a^2 in target then return fail; fi;
    rows := List(basis,x->C10DVec(pc,Image(epi,Comm(x,a))));
    sol := SolutionMat(rows,C10DVec(pc,Image(epi,a^-2)));
    if sol=fail then return fail; fi;
    directions := List(NullspaceMat(rows),v->C10DMul(basis,v));
    return [a*C10DMul(basis,sol),directions];
end;;

C10DQuadratics := [];;
C10DFamilies := [];;
for C10Da in C10DProducts(C10D2) do
    if C10Da=C10DId then continue; fi;
    C10DCub := C10DAffine(C10Da,C10D3,C10DE6,C10DPC5,C10DS[5]);
    if C10DCub=fail then continue; fi;
    Add(C10DQuadratics,C10Da);
    for C10Db in C10DProducts(C10DCub[2]) do
        C10DQuart := C10DAffine(C10DCub[1]*C10Db,C10D4,C10DE7,C10DPC6,C10DS[6]);
        if C10DQuart=fail then continue; fi;
        if not C10DQuart[1]^2 in C10DS[7] then Error("Square through degree six failed"); fi;
        Add(C10DFamilies,C10DQuart);
    od;
od;
Print("Admissible prefixes: ",Length(C10DQuadratics)," nonzero quadratic types, ",
      Length(C10DFamilies)," affine quartic families\n");
Print("Quartic family direction rank distribution: ",Collected(List(C10DFamilies,f->Length(f[2]))),"\n");

C10DTests := [0,0];;
C10DFailed := [0,0];;
C10DActive := [];;
C10DRecord := function(x,y,cat)
    local defect;
    C10DTests[cat] := C10DTests[cat]+1;
    defect := Comm(x,y)^2;
    if defect=C10DId then return; fi;
    C10DFailed[cat] := C10DFailed[cat]+1;
    if Length(C10DActive)<64 then Add(C10DActive,[x,y,defect]); fi;
end;;

# If both inputs start in gamma_3 their commutator belongs to the
# elementary gamma_6. If exactly one starts in gamma_3, only its cubic
# coordinates and the other's quadratic coordinates can contribute.
for C10Da in C10DProducts(C10D3) do
    if not C10Da^2 in C10DS[7] then continue; fi;
    for C10Db in C10DQuadratics do C10DRecord(C10Da,C10Db,1); od;
od;

# With two quadratic inputs the square of their commutator is jointly
# affine in the quartic corrections. A quartic variation changes the
# commutator in gamma_6, and changes its square only by the bracket of
# that variation with the original weight-four commutator in gamma_10.
for C10Di in [1..Length(C10DFamilies)] do
    C10Dx := C10DFamilies[C10Di];
    for C10Dj in [1..C10Di] do
        C10Dy := C10DFamilies[C10Dj];
        C10DRecord(C10Dx[1],C10Dy[1],2);
        for C10DShift in C10Dx[2] do C10DRecord(C10Dx[1]*C10DShift,C10Dy[1],2); od;
        for C10DShift in C10Dy[2] do C10DRecord(C10Dx[1],C10Dy[1]*C10DShift,2); od;
    od;
od;
Print("Class-ten zero-parity tests [cubic/quadratic, quadratic/quadratic]: ",
      C10DTests,", nonzero relaxed tests ",C10DFailed,"\n");
if C10DTests<>[78,79152] or C10DFailed<>[0,0] then
    Error("Unexpected class-ten derived-pair certificate");
fi;
