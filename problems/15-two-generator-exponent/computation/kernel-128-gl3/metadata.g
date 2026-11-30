LoadPackage("smallgrp");;
SizeScreen([200,24]);;
Meta := function(id)
  local k,z,der,q,omegaz,zsquare,commline;
  k := SmallGroup(128,id);
  z := Centre(k);
  der := DerivedSubgroup(k);
  q := k/z;
  omegaz := Group(Filtered(AsList(z),x->Order(x)<=2));
  zsquare := Group(List(AsList(z),x->x^2));
  commline := Intersection(der,omegaz);
  Print(id,", structure ",StructureDescription(k),", central quotient ",
        StructureDescription(q),", derived/center involutions ",Size(commline),
        ", center squares ",Size(zsquare),", derived involutions plus center squares ",
        Size(ClosureGroup(commline,zsquare)),"\n");
  if id=2320 then
    Print("2320 elementary center ",IsElementaryAbelian(z),
          ", elementary central quotient ",IsElementaryAbelian(q),"\n");
  elif id=2322 then
    Print("2322 elementary quotient by center involutions ",IsElementaryAbelian(k/omegaz),
          ", quotient order ",Size(k/omegaz),", characteristic central line order ",
          Size(z)/Size(omegaz),", center involution subgroup exponent ",Exponent(omegaz),"\n");
  fi;
end;;
for id in [1599,2306,2307,2308,2320,2322] do Meta(id); od;
QUIT;
