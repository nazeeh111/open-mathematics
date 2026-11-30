# Enumerate all order-256 2-groups admitting an automorphism of order five.
LoadPackage("smallgrp");;
SizeScreen([200,24]);;

CentralProducts := function()
  local groups, factors, n, i, m, f, c, z, central, r, tails, t, p, first,
        second, relators, j, kernel, quotient, id;
  groups := [];
  factors := [];
  for n in [16,32,64] do
    for i in [1..NumberSmallGroups(n)] do
      m := SmallGroup(n,i);
      f := FrattiniSubgroup(m);
      if n/Size(f)<>16 or Exponent(m)>4 or
           not IsSubgroup(Centre(m),f) or Exponent(f)>2 then
        continue;
      fi;
      if Size(AutomorphismGroup(m)) mod 5=0 then
        Add(factors,[n,i]);
      fi;
    od;
  od;
  Print("Moved factors ",factors,"\n");
  for id in factors do
    m := SmallGroup(id[1],id[2]);
    f := FrattiniSubgroup(m);
    r := LogInt(Size(f),2);
    first := Pcgs(f);
    for i in [1..NumberSmallGroups(16)] do
      c := SmallGroup(16,i);
      z := Centre(c);
      central := Filtered(AsList(z),x->Order(x)=2);
      p := DirectProduct(m,c);
      second := Embedding(p,2);
      tails := Filtered(Tuples(central,r),v->Size(Group(v,One(c)))=2^r);
      for t in tails do
        relators := List([1..r],j->Image(Embedding(p,1),first[j])*Image(second,t[j]));
        kernel := Group(relators,One(p));
        quotient := p/kernel;
        if Size(quotient)<>256 then Error("incorrect central-product order"); fi;
        AddSet(groups,IdGroup(quotient)[2]);
      od;
    od;
  od;
  return groups;
end;;

BuildCentralGroup := function(square, polar)
  local free, generators, collector, central, i, j, n;
  free := FreeGroup(8);
  generators := GeneratorsOfGroup(free);
  collector := SingleCollector(free,List([1..8],i->2));
  central := function(v)
    local w,k;
    w := One(free);
    for k in [1..4] do
      if v[k]<>Zero(GF(2)) then w:=w*generators[4+k]; fi;
    od;
    return w;
  end;
  for i in [1..4] do
    SetPower(collector,i,central(square[i]));
  od;
  n := 0;
  for i in [1..4] do
    for j in [i+1..4] do
      n := n+1;
      SetConjugate(collector,j,i,generators[j]*central(polar[n]));
    od;
  od;
  return GroupByRws(collector);
end;;

MovingFrattini := function()
  local f, vectors, step, orbits, uncovered, v, o, basis, features, choice,
        values, i, j, a, square, polar, rows, group, equivariant, epi, groups;
  f := GF(2);
  vectors := Tuples([Zero(f),One(f)],4);
  step := v->[v[4],v[1]+v[4],v[2]+v[4],v[3]+v[4]];
  uncovered := [2..16];
  orbits := [];
  while Length(uncovered)>0 do
    v := vectors[uncovered[1]];
    o := [];
    for i in [1..5] do
      Add(o,Position(vectors,v));
      v := step(v);
    od;
    if Length(Set(o))<>5 then Error("expected an order-five orbit"); fi;
    Add(orbits,o);
    uncovered := Difference(uncovered,o);
  od;
  basis := IdentityMat(4,f);
  features := List(vectors,v->Concatenation(v,
    Concatenation(List([1..4],i->List([i+1..4],j->v[i]*v[j])))));
  equivariant := 0;
  epi := 0;
  groups := [];
  for choice in Tuples(vectors,3) do
    values := [vectors[1]];
    for i in [1..3] do
      a := choice[i];
      for j in orbits[i] do
        values[j] := a;
        a := step(a);
      od;
    od;
    square := List(basis,v->values[Position(vectors,v)]);
    polar := [];
    for i in [1..4] do
      for j in [i+1..4] do
        Add(polar,values[Position(vectors,basis[i]+basis[j])]+square[i]+square[j]);
      od;
    od;
    rows := Concatenation(square,polar);
    if features*rows<>values then continue; fi;
    equivariant := equivariant+1;
    if RankMat(rows)<>4 then continue; fi;
    epi := epi+1;
    group := BuildCentralGroup(square,polar);
    if Size(group)<>256 or Size(FrattiniSubgroup(group))<>16 then
      Error("incorrect class-two construction");
    fi;
    AddSet(groups,IdGroup(group)[2]);
  od;
  Print("Equivariant quadratic maps ",equivariant,", surjective spans ",epi,"\n");
  return groups;
end;;

stationary := CentralProducts();;
moving := MovingFrattini();;
Print("Pointwise fixed Frattini identifiers (",Length(stationary),"): ",stationary,"\n");
Print("Nontrivial Frattini action identifiers (",Length(moving),"): ",moving,"\n");
candidates := Union(stationary,moving);;
Print("Total distinct order-256 identifiers ",Length(candidates),"\n");

Assess := function(ids)
  local k, a, o, z, der, id, order, metadata, actionTrivial, top,
        tsh, dim, omega, retained, divisible, nonsolvable, oneCopy;
  retained := [];
  divisible := [];
  nonsolvable := [];
  for id in ids do
    k := SmallGroup(256,id);
    if IsAbelian(k) then continue; fi;
    z := Centre(k);
    der := DerivedSubgroup(k);
    a := AutomorphismGroup(k);
    order := Size(a)*Size(z)/Size(k);
    if order mod 960<>0 then continue; fi;
    Add(divisible,id);
    o := a/InnerAutomorphismsAutomorphismGroup(a);
    if IsSolvable(o) then continue; fi;
    Add(nonsolvable,id);
    top := Group(List(AsList(z),x->x^(Exponent(k)/2)));
    actionTrivial := Size(AutomorphismGroup(z)) mod 960<>0 or
                        (IsElementaryAbelian(z) and Size(z)<=16);
    oneCopy := Size(Intersection(top,der))>1 and not actionTrivial;
    if not oneCopy and order mod 15360<>0 then continue; fi;
    if Size(der)=2 and actionTrivial then
      tsh := k/z;
      if not IsElementaryAbelian(tsh) then Error("non-elementary quotient"); fi;
      dim := LogInt(Size(tsh),2);
      if dim<=4 then
        omega := Filtered(AsList(z),x->Order(x)<=2);
        if dim*(LogInt(Length(omega),2)-1)<8 then continue; fi;
      fi;
    fi;
    metadata := [id,order,Exponent(k),AbelianInvariants(z),
                 AbelianInvariants(der),Size(PCore(o,2)),oneCopy];
    Add(retained,metadata);
  od;
  Print("Nonabelian identifiers with 960 dividing outer order: ",divisible,"\n");
  Print("Among those, nonsolvable outer group: ",nonsolvable,"\n");
  Print("Retained [identifier, outer order, exponent, center invariants, derived invariants, O2 order, one-copy allowed]:\n");
  for metadata in retained do Print(metadata,"\n"); od;
  Print("Total retained ",Length(retained),"\n");
end;;

Assess(candidates);
QUIT;
