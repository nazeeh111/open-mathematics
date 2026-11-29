# Count all ordered pairs, grouped by simultaneous conjugacy.
point := function(i,j) return 1 + (i mod 9) + 9*(j mod 3); end;;
affine := function(action)
    local images, i, j;
    images := [];
    for j in [0..2] do
        for i in [0..8] do Add(images, action(i,j)); od;
    od;
    return PermList(images);
end;;
u := affine(function(i,j) return point(i+1,j); end);;
v := affine(function(i,j) return point(i,j+1); end);;
a := affine(function(i,j) return point(i-3*j,i+j); end);;
t := affine(function(i,j) return point(-i+3*j,j); end);;
g := Group(u,v,a,t);; b := Group(u,v);;
pi := NaturalHomomorphismByNormalSubgroup(g,b);;
if Size(g) <> 162 or Size(Image(pi)) <> 6 or Exponent(g) <> 18
    then Error("unexpected group"); fi;
pairs := 0;; surj := 0;; full := 0;; both := 0;;
for cc in ConjugacyClasses(g) do
    x := Representative(cc);
    for orb in Orbits(Centralizer(g,x), Elements(g), OnPoints) do
        y := orb[1];
        weight := Size(cc)*Length(orb);
        k := Group(x,y);
        hitsQuotient := Size(Image(pi,k)) = 6;
        hitsExponent := Lcm(List(Elements(k), Order)) = 18;
        pairs := pairs+weight;
        if hitsQuotient then surj := surj+weight; fi;
        if hitsExponent then full := full+weight; fi;
        if hitsQuotient and hitsExponent then both := both+weight; fi;
    od;
od;
if [pairs,surj,full,both] <> [162^2,13122,4374,0] then Error("pair counts"); fi;
Print("ordered pairs, quotient, exponent, both: ", [pairs,surj,full,both], "\n");
QUIT;
