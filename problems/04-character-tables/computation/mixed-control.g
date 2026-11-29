# GAP 4.15.1. A mixed-order 2/3 control for the fusion condition.
F := GF(16);;
basis := BasisVectors(Basis(F));;
points := Tuples(AsList(F), 2);;
asPerm := f -> PermList(List(points, x -> Position(points, f(x))));;
centerMoves := List(basis, b -> asPerm(x -> [x[1],x[2]+b]));;
addMoves := List(basis, a -> asPerm(x -> [a+x[1],x[2]]));;
skewMoves := List(basis, a -> asPerm(x -> [a+x[1],x[2]+a*x[1]^2]));;
shears := List(basis, t -> asPerm(x -> [x[1],x[2]+t*x[1]^8]));;
alpha := Z(16)^3;;
dilation := asPerm(x -> [alpha*x[1],alpha^3*x[2]]);;
A := Group(shears);;
B := Group(Concatenation(shears,[dilation]));;
N := Group(Concatenation(centerMoves,skewMoves));;
G := Group(Concatenation(centerMoves,addMoves,GeneratorsOfGroup(B)));;
H := Group(Concatenation(GeneratorsOfGroup(N),GeneratorsOfGroup(B)));;
if [Size(G), Size(H), Size(N), Size(A), Size(B)] <> [20480,20480,256,16,80]
    or not IsAbelian(B) or DerivedSubgroup(H) <> N then
    Error("group structure mismatch");
fi;
if [DerivedLength(G),DerivedLength(H)] <> [2,3] then Error("length mismatch"); fi;
for orbit in OrbitsDomain(A, AsList(N), OnPoints) do
    # Test the whole orbit for each generator.
    if not ForAll(GeneratorsOfGroup(N), n -> ForAll(orbit, x -> x^n in orbit)) then
        Error("orbit unstable under conjugation");
    fi;
od;
ordinary := g -> List(Irr(CharacterTable(Image(IsomorphismPcGroup(g)))), List);;
leftTable := ordinary(G);;
rightTable := ordinary(H);;
cert := TransformingPermutations(leftTable,rightTable);;
if cert = fail or Permuted(List(leftTable,r -> Permuted(r,cert.columns)),cert.rows) <> rightTable then
    Error("ordinary table certificate failed");
fi;
Print("order 20480; derived lengths [2,3]; shear orbits verified; matched ",
      Length(leftTable)," rows and columns\n");
QUIT_GAP(0);
