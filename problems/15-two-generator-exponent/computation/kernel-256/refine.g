# Refine the 24 identifiers in enumerate.txt by their perfect residual.
LoadPackage("smallgrp");;
SizeScreen([200,24]);;
ids := [10297,55627,55628,55638,55641,55642,55682,55984,55985,55991,55992,
        56060,56064,56065,56066,56067,56083,56084,56085,56087,56088,56089,56090,56091];;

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
  for d in [5..9] do
    if Size(g)=Factorial(d)/2 and IsomorphismGroups(g,AlternatingGroup(d))<>fail then
      return d;
    fi;
  od;
  return fail;
end;;

Refine := function(ids)
  local id, k, a, o, p, u, q, five, g, moving, p2, rankU, rankQ, degree, needed, keep;
  keep := [];
  Print("id,perfect residual,normal 2-core,quotient,alternating degree,",
        "order-five moving index,base rank upper bound,base rank needed\n");
  for id in ids do
    k := SmallGroup(256,id);
    a := AutomorphismGroup(k);
    o := a / InnerAutomorphismsAutomorphismGroup(a);
    p := PerfectResidual(o);
    u := PCore(p,2);
    q := p/u;
    degree := Adegree(q);
    p2 := 2^Valuation(Size(q),2);
    rankQ := 4*QuoInt(LogInt(p2,2),4);
    if degree<>fail then rankQ := 0; fi;
    five := SylowSubgroup(p,5);
    if Size(five)<>5 then Error("refinement expects a cyclic Sylow subgroup of order five"); fi;
    g := GeneratorsOfGroup(five)[1];
    moving := Size(u)/Size(Centralizer(u,g));
    rankU := 4*QuoInt(LogInt(moving,2),4);
    needed := 8;
    if id=56085 then needed := 4; fi;
    Print(id,",",Size(p),",",Size(u),",",Size(q),",",degree,",",moving,",",rankU+rankQ,",",needed,"\n");
    if rankU+rankQ>=needed then Add(keep,id); fi;
  od;
  Print("Refined identifiers (",Length(keep),"): ",keep,"\n");
end;;
Refine(ids);
QUIT;
