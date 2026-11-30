# GAP 4.15.1 with SmallGrp.
LoadPackage("smallgrp");;
SizeScreen([200,24]);;
Scan := function()
  local id,k,e,l,z,omega,der,s,f,a,o,sz,need,retained,counts;
  counts := [0,0,0,0,0,0];
  retained := [];
  Print("id,exponent,center,derived,Frattini rank,outer order,required outer divisor\n");
  for id in [1..NumberSmallGroups(128)] do
    k := SmallGroup(128,id);
    counts[1] := counts[1]+1;
    if IsAbelian(k) then continue; fi;
    f := FrattiniSubgroup(k);
    if Size(f)>16 then continue; fi;
    counts[2] := counts[2]+1;
    e := Exponent(k);
    l := Filtered(AsList(k),v->Order(v)<=e/2);
    if Size(Group(l))=Length(l) then continue; fi;
    counts[3] := counts[3]+1;
    z := Centre(k);
    der := DerivedSubgroup(k);
    omega := Group(Filtered(AsList(z),v->Order(v)<=2));
    s := Size(omega);
    # In binary rank 2 there is no factor 7. In rank 3, a characteristic
    # proper nonzero subspace also removes factor 7 from the action.
    if s=4 or (s=8 and Size(Intersection(omega,der)) in [2,4]) then
      continue;
    fi;
    counts[4] := counts[4]+1;
    need := 10752;
    if Exponent(z)<e or s<=4 or
       (s=8 and Size(Intersection(omega,der)) in [2,4]) then
      need := 86016;
    fi;
    a := AutomorphismGroup(k);
    sz := Size(a)*Size(z)/128;
    if sz mod need<>0 then continue; fi;
    counts[5] := counts[5]+1;
    o := a/InnerAutomorphismsAutomorphismGroup(a);
    if IsSolvable(o) then continue; fi;
    counts[6] := counts[6]+1;
    Add(retained,[id,need]);
    Print(id,",",e,",",AbelianInvariants(z),",",AbelianInvariants(der),",",
          LogInt(128/Size(f),2),",",sz,",",need,"\n");
  od;
  Print("Counts catalog, nonabelian and rank, exponent, central descent, outer divisor, nonsolvable ",counts,"\n");
  Print("Retained [id, divisor] ",retained,"\n");
end;;
Scan();
QUIT;
