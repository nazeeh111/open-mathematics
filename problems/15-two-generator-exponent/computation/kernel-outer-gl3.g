# GAP 4.15.1 with the SmallGrp library.
LoadPackage("smallgrp");;
for n in [2,4,8,16,32,64,128] do
  tested := 0;; retained := [];;
  for i in [1 .. NumberSmallGroups(n)] do
    k := SmallGroup(n,i);;
    if IsAbelian(k) or Size(k)/Size(FrattiniSubgroup(k)) < 8 then
      continue;
    fi;
    tested := tested + 1;;
    aut := AutomorphismGroup(k);;
    o := Size(aut)*Size(Centre(k))/n;;
    if o mod 10752 = 0 then
      Add(retained,[i,o,Exponent(k),Exponent(Centre(k))]);
    fi;
  od;
  Print(n,": ",tested," tested, [id, outer order, exponent, center exponent] ",
        retained,"\n");
  if Length(retained)>0 then break; fi;
od;
QUIT;
