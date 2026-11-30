# Enumerate the stationary and central-moving Frattini cases at order 512.
LoadPackage("smallgrp");;
SizeScreen([200,24]);;

KernelFingerprint := function(k)
  local z, f;
  z := Centre(k);
  f := FrattiniSubgroup(k);
  return [Exponent(k), AbelianInvariants(z), AbelianInvariants(DerivedSubgroup(k)),
          Size(f), Exponent(f), List([1,2,4,8,16],n->Number(AsList(k),x->Order(x)=n))];
end;;

StoreKernel := function(groups,k,tag)
  if IsAbelian(k) then return; fi;
  Add(groups,[k,tag]);
end;;

Stationary := function()
  local groups, factors, n, i, m, f, c, aut, central, r, tails, t, p,
        first, relators, j, kernel, quotient, id;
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
    for i in [1..NumberSmallGroups(32)] do
      c := SmallGroup(32,i);
      central := Filtered(AsList(Centre(c)),x->Order(x)=2);
      tails := Filtered(Tuples(central,r),v->Size(Group(v,One(c)))=2^r);
      if IsEmpty(tails) then continue; fi;
      aut := AutomorphismGroup(c);
      tails := OrbitsDomain(aut,tails,{v,g}->List(v,x->Image(g,x)));
      p := DirectProduct(m,c);
      for t in List(tails,Representative) do
        relators := List([1..r],
          j->Image(Embedding(p,1),first[j])*Image(Embedding(p,2),t[j]));
        kernel := Group(relators,One(p));
        quotient := p/kernel;
        if Size(quotient)<>512 then Error("incorrect central-product order"); fi;
        StoreKernel(groups,quotient,["fixed",id,i,List(t,x->Position(AsList(c),x))]);
      od;
    od;
  od;
  return groups;
end;;

BuildCentralGroup := function(square,polar)
  local input, output, free, generators, collector, central, i, j, n;
  input := Length(square);
  output := Length(square[1]);
  free := FreeGroup(input+output);
  generators := GeneratorsOfGroup(free);
  collector := SingleCollector(free,List([1..input+output],i->2));
  central := function(v)
    local w,k;
    w := One(free);
    for k in [1..output] do
      if v[k]<>Zero(GF(2)) then w := w*generators[input+k]; fi;
    od;
    return w;
  end;
  for i in [1..input] do
    SetPower(collector,i,central(square[i]));
  od;
  n := 0;
  for i in [1..input] do
    for j in [i+1..input] do
      n := n+1;
      SetConjugate(collector,j,i,generators[j]*central(polar[n]));
    od;
  od;
  return GroupByRws(collector);
end;;

FeatureAction := function(source,feature)
  local basis, initial, action, input, i, j;
  input := Length(source);
  basis := IdentityMat(input,GF(2));
  initial := List(basis,v->feature(v*source));
  action := ShallowCopy(initial);
  for i in [1..input] do
    for j in [i+1..input] do
      Add(action,feature((basis[i]+basis[j])*source)+initial[i]+initial[j]);
    od;
  od;
  return action;
end;;

Moving := function(input,output)
  local f, zero, one, step, feature, action, outputAction, inputAction,
        n, i, j, elementary, equations, solution, groups, maps, spanning,
        block, rows, g, blocks, orbit, primitive, powers, generator, scalar,
        left, right, source, target, representative;
  f := GF(2);
  zero := Zero(f);
  one := One(f);
  step := v->Concatenation([v[4],v[1]+v[4],v[2]+v[4],v[3]+v[4]],v{[5..Length(v)]});
  feature := v->Concatenation(v,Concatenation(List([1..Length(v)],
    i->List([i+1..Length(v)],j->v[i]*v[j]))));
  inputAction := List(IdentityMat(input,f),step);
  action := FeatureAction(inputAction,feature);
  outputAction := List(IdentityMat(output,f),step);
  n := Length(action);
  equations := [];
  for i in [1..n] do
    for j in [1..output] do
      elementary := NullMat(n,output,f);
      elementary[i][j] := one;
      Add(equations,Concatenation(action*elementary-elementary*outputAction));
    od;
  od;
  solution := NullspaceMat(equations);
  groups := [];
  maps := 0;
  spanning := 0;
  powers := List([0..3],i->List(IdentityMat(4,f),step)^i);
  primitive := fail;
  for scalar in Tuples([zero,one],4) do
    generator := Sum(List([1..4],i->scalar[i]*powers[i]));
    if RankMat(generator)=4 and Order(generator)=15 then
      primitive := generator;
      break;
    fi;
  od;
  if primitive=fail then Error("no primitive scalar"); fi;
  source := IdentityMat(input,f);
  target := IdentityMat(output,f);
  for i in [1..4] do
    for j in [1..4] do
      source[i][j] := primitive[i][j];
      target[i][j] := primitive[i][j];
    od;
  od;
  left := List([0..14],i->FeatureAction(source^i,feature));
  right := List([0..14],i->target^i);
  blocks := Set(Tuples([zero,one],Length(solution)),block->block*solution);
  maps := Length(blocks);
  while not IsEmpty(blocks) do
    block := blocks[1];
    rows := List([1..n],i->block{[(i-1)*output+1..i*output]});
    orbit := Set(Concatenation(List(left,a->List(right,b->Concatenation(a*rows*b)))));
    blocks := Difference(blocks,orbit);
    if RankMat(rows)<>output then continue; fi;
    spanning := spanning+Length(orbit);
    g := BuildCentralGroup(rows{[1..input]},rows{[input+1..n]});
    if Size(g)<>512 or Size(FrattiniSubgroup(g))<>2^output then
      Error("incorrect class-two construction");
    fi;
    representative := List(block,IntFFE);
    StoreKernel(groups,g,["moving",input,output,representative]);
  od;
  Print("Moving ",input," → ",output,": ",maps," maps, ",spanning," spanning\n");
  return groups;
end;;

stationary := Stationary();;
moving45 := Moving(4,5);;
moving54 := Moving(5,4);;
Print("Stationary nonabelian presentations ",Length(stationary),"\n");
Print("Moving 4 → 5 nonabelian presentations ",Length(moving45),"\n");
Print("Moving 5 → 4 nonabelian presentations ",Length(moving54),"\n");
candidates := ShallowCopy(stationary);;
for entry in Concatenation(moving45,moving54) do
  StoreKernel(candidates,entry[1],entry[2]);
od;
for sign in ["+","-"] do
  StoreKernel(candidates,ExtraspecialGroup(512,sign),["extraspecial",sign]);
od;
Print("Total nonabelian presentations (before isomorphism) ",Length(candidates),"\n");;
FilterKernel := function(k)
  local z, omega, lower, section, aut, outer, order, e, top, full, actionTrivial, involutions;
  z := Centre(k);
  omega := Group(Filtered(AsList(z),x->Order(x)<=2),One(k));
  lower := [DerivedSubgroup(k), FrattiniSubgroup(k), Group(List(AsList(z),x->x^2),One(k))];
  if Size(omega) in [4,8] or (Size(omega)=16 and
      ForAny(lower,m->Size(Intersection(m,omega)) in [2,4,8])) then
    return "central descent";
  fi;
  if IsElementaryAbelian(z) and Size(k/z)<=4 then return "short central quotient"; fi;
  section := k/z;
  e := Exponent(k);
  if e>=8 then
    involutions := Group(Filtered(AsList(k),x->Order(x)<=2),One(k));
    if Exponent(involutions)=2 then return "involution-generated descent"; fi;
  fi;
  actionTrivial := Size(AutomorphismGroup(z)) mod 960<>0 or
                     (IsElementaryAbelian(z) and Size(z)<=16);
  if e>=8 and Exponent(z)<=2 and Exponent(Centre(section))<=2 and
      Exponent(section/Centre(section))<=2 and
      Size(AutomorphismGroup(section)) mod 5<>0 then
    return "exponent from inner central-quotient action";
  fi;
  top := Group(List(AsList(z),x->x^(e/2)),One(k));
  full := Size(Intersection(top,DerivedSubgroup(k)))=1 or actionTrivial;
  aut := AutomorphismGroup(k);
  order := Size(aut)*Size(z)/Size(k);
  if order mod 960<>0 or (full and order mod 15360<>0) then return "outer divisor"; fi;
  outer := aut/InnerAutomorphismsAutomorphismGroup(aut);
  if IsSolvable(outer) then return "soluble outer group"; fi;
  return ["open",order,Size(PCore(outer,2)),full];
end;;

FilterCandidates := function(entries)
  local retained, entry, result, fingerprint, other;
  retained := [];
  for entry in entries do
    result := FilterKernel(entry[1]);
    if not IsList(result) or IsString(result) then continue; fi;
    fingerprint := KernelFingerprint(entry[1]);
    other := First(retained,r->r[3]=fingerprint and IsomorphismGroups(r[1],entry[1])<>fail);
    if other=fail then
      Add(retained,[entry[1],entry[2],fingerprint,result]);
      Print("Retained ",entry[2]," ",fingerprint," ",result,"\n");
    fi;
  od;
  Print("Total retained (deduplicated) ",Length(retained),"\n");
end;;

if IsBound(KERNEL512_FILTER) and KERNEL512_FILTER then
  FilterCandidates(candidates);
fi;
QUIT;
