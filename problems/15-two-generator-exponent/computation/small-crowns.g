# GAP 4.15.1. All vectors are row vectors, acting on the right.
# Enumerate assignments of generator values in V and test the cocycle law
# on every positive Cayley edge. Values on a generating pair determine a cocycle.
CheckModule := function(label, a, b, v)
    local h, el, gen, next, cob, count, x, y, deltas, val, i, j, k, z, ok;
    gen := [a,b];
    h := Group(gen);
    # Use a breadth-first ordering so parent values are always available.
    el := [One(h)];
    i := 1;
    while i <= Length(el) do
        for z in gen do
            if not el[i]*z in el then Add(el,el[i]*z); fi;
        od;
        i := i+1;
    od;
    next := List(el, g -> List(gen, s -> Position(el, g*s)));
    cob := Set(List(v, u -> [u*a-u,u*b-u]));
    count := 0;
    for x in v do
        for y in v do
            deltas := [x,y];
            val := [Zero(x)];
            ok := true;
            for i in [1..Length(el)] do
                for j in [1,2] do
                    k := next[i][j];
                    z := val[i]*gen[j]+deltas[j];
                    if IsBound(val[k]) then
                        if val[k] <> z then ok := false; break; fi;
                    else val[k] := z;
                    fi;
                od;
                if not ok then break; fi;
            od;
            if ok then count := count+1; fi;
        od;
    od;
    Print(label," |H|=",Size(h)," |V|=",Length(v)," |Z1|=",count,
          " |B1|=",Size(cob)," |H1|=",count/Size(cob),"\n");
end;
f := GF(2);;
v3 := AsList(f^3);;
a := [[1,1,0],[0,1,0],[0,0,1]]*One(f);;
b := [[0,1,0],[0,0,1],[1,0,0]]*One(f);;
h := Group(a,b);;
if Size(h)<>168 then Error("GL(3,2) generators"); fi;
maxes := List(ConjugacyClassesMaximalSubgroups(h), Representative);;
Print("GL(3,2) maximal subgroup orders: ",SortedList(List(maxes,Size)),
      "; all soluble: ",ForAll(maxes,IsSolvableGroup),"\n");
CheckModule("GL(3,2) natural",a,b,v3);
f4 := GF(4);; w := Z(4);;
a := [[1,1],[0,1]]*One(f4);;
b := [[0,1],[1,w]]*One(f4);;
CheckModule("A5 natural restricted from F4",a,b,AsList(f4^2));
# Even-coordinate-sum subspace of F2^5, basis e_i + e_5.
PermMatrix4 := function(s)
    local mat, i, j;
    mat := NullMat(4,4,f);
    for i in [1..4] do
        for j in [i^s,5^s] do
            if j<=4 then mat[i][j] := mat[i][j]+One(f); fi;
        od;
    od;
    return mat;
end;
CheckModule("A5 deleted permutation",PermMatrix4((1,2)(3,4)),
            PermMatrix4((1,3,5)),AsList(f^4));
QUIT;
