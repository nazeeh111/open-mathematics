# Characteristic-factor test on both cubic constituents for order seven.
LoadPackage("smallgrp");;
SizeScreen([200,24]);;

PerfectResidual := function(g)
  local h;
  repeat
    h := DerivedSubgroup(g);
    if h=g then return g; fi;
    g := h;
  until false;
end;;

Adegree := function(g)
  local d;
  for d in [7..13] do
    if Size(g)=Factorial(d)/2 and IsomorphismGroups(g,AlternatingGroup(d))<>fail then
      return d;
    fi;
  od;
  return fail;
end;;

LayerFactors := function(u,g)
  local next,q,pc,m,vector,field,poly,x,f,h,counts,k;
  field := GF(2);
  x := Indeterminate(field);
  f := x^3+x+One(field);
  h := x^3+x^2+One(field);
  counts := [0,0,0];
  while Size(u)>1 do
    next := FrattiniSubgroup(u);
    q := NaturalHomomorphismByNormalSubgroup(u,next);
    pc := Pcgs(Image(q));
    m := [];
    for vector in pc do
      Add(m,ExponentsOfPcElement(pc,Image(q,PreImagesRepresentative(q,vector)^g)));
    od;
    poly := CharacteristicPolynomial(field,field,m*One(field));
    for k in Factors(poly) do
      if k=f then counts[1] := counts[1]+1;
      elif k=h then counts[2] := counts[2]+1;
      else counts[3] := counts[3]+1; fi;
    od;
    u := next;
  od;
  return counts;
end;;

Assess := function(ids)
  local c,id,need,k,a,o,p,u,q,degree,possible,sy,gs,g,f,bound,tests,keep;
  keep := [];
  Print("id,perfect residual,normal 2-core,quotient,alternating degree,maximum quotient copies,",
        "Sylow seven order,core cubic factors,maximum combined copies,needed copies\n");
  for c in ids do
    id := c[1]; need := c[2];
    k := SmallGroup(128,id);
    a := AutomorphismGroup(k);
    o := a/InnerAutomorphismsAutomorphismGroup(a);
    p := PerfectResidual(o);
    u := PCore(p,2);
    q := p/u;
    degree := Adegree(q);
    if Size(q) mod 168<>0 then Error("candidate cannot project onto GL3(2)"); fi;
    possible := QuoInt(Valuation(Size(q)/168,2),3);
    if degree<>fail then possible := Minimum(1,possible); fi;
    sy := SylowSubgroup(p,7);
    if Exponent(sy)<>7 then Error("an order-seven lift is not guaranteed"); fi;
    gs := Filtered(AsList(sy),v->Order(v)=7);
    tests := [];
    bound := 0;
    for g in gs do
      # Cyclic subgroups suffice. The two cubic types can swap under powering.
      if ForAny(tests,w->g in Group(w[1])) then continue; fi;
      f := LayerFactors(u,g);
      bound := Maximum(bound,Maximum(f{[1,2]})+possible);
      Add(tests,[g,f]);
    od;
    Print(id,",",Size(p),",",Size(u),",",Size(q),",",degree,",",
          possible,",",Size(sy),",",Set(List(tests,t->t[2])),",",bound,",",need,"\n");
    if bound>=need then Add(keep,id); fi;
  od;
  Print("Retained ",keep,"\n");
end;;

Assess([[1599,3],[2306,3],[2307,3],[2308,3],[2320,3],[2322,2]]);
QUIT;
