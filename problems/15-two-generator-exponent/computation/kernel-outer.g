# GAP 4.15.1 with the SmallGrp library.
LoadPackage("smallgrp");;
TwoPart := function(n)
  return 2^Valuation(n,2);
end;;
HalfPowerCenter := function(z,e)
  return Group(List(AsList(z),x->x^(e/2)));
end;;
for n in [2,4,8,16,32,64,128] do
  tested := 0;; divisor := [];; perfect := [];; retained := [];;
  for i in [1 .. NumberSmallGroups(n)] do
    k := SmallGroup(n,i);;
    if IsAbelian(k) then continue; fi;
    if Size(k)/Size(FrattiniSubgroup(k)) < 16 then
      continue;
    fi;
    tested := tested + 1;;
    z := Centre(k);;
    aut := AutomorphismGroup(k);;
    outerSize := Size(aut)*Size(z)/n;;
    if outerSize mod 960 <> 0 then continue; fi;
    Add(divisor,i);
    if IsSolvable(aut / InnerAutomorphismsAutomorphismGroup(aut)) then
      continue;
    fi;
    Add(perfect,i);
    e := TwoPart(Exponent(k));;
    intersection := Size(Intersection(HalfPowerCenter(z,e),DerivedSubgroup(k)));;
    if outerSize mod 15360 <> 0 and intersection=1 then
      continue;
    fi;
    Add(retained,[i,outerSize,e,TwoPart(Exponent(z)),intersection]);
  od;
  Print(n,": ",tested," tested, divisible ",divisor,", nonsolvable ",perfect,
        ", retained ",retained,"\n");
  if Length(retained)>0 then break; fi;
od;
QUIT;
