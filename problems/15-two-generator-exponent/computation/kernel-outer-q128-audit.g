LoadPackage("smallgrp");;
SizeScreen([160,24]);;
for id in [2162,2305,2320,2321,2324,2325] do
  k := SmallGroup(128,id);;
  a := AutomorphismGroup(k);;
  o := a / InnerAutomorphismsAutomorphismGroup(a);;
  z := Centre(k);;
  Print(id,": exp ",Exponent(k),", Frattini quotient ",128/Size(FrattiniSubgroup(k)),
        ", center ",AbelianInvariants(z),", center automorphism order ",Size(AutomorphismGroup(z)),
        ", derived ",AbelianInvariants(DerivedSubgroup(k)),", outer order ",Size(o),"\n");
  if id in [2320,2321] then
    if id=2320 then
      t := DihedralGroup(8);;
    else
      t := QuaternionGroup(8);;
    fi;
    const := DirectProduct(t,ElementaryAbelianGroup(16));;
    Print("  direct-product isomorphism: ",IsomorphismGroups(k,const)<>fail,"\n");
  fi;
od;
QUIT;
