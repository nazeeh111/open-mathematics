# Characterize the orbit in the genuine subgroup by matching the upper and lower actions.
if not IsBound(acToBase) then Read("adjacent_centralizer_descent.g"); fi;
romV := acMarks[1];; romB := acMarks[4];; romC := acMarks[3];;
romF := Group(acMarks{[2,3,4]});; romD := Group(romB,romC);;
romOrbit := AsSet(Orbit(romD,romV));; romSpan := Group(romOrbit);;
romAction := ActionHomomorphism(romF,romOrbit,OnPoints);;
if Size(romD)<>8 or Size(romOrbit)<>8 or AsSet(Orbit(romF,romV))<>romOrbit or
   Size(Image(romAction))<>8 or not IsOne(Image(romAction,acMarks[2])) or
   not IsElementaryAbelian(romSpan) or Size(romSpan)<>128 or
   Size(Intersection(romF,romSpan))<>1 or Size(romF)<>2048 or
   Size(Image(acToBase,romSpan))<>32 or Size(Set(romOrbit,x->Image(acToBase,x)))<>8 then
    Error("Unexpected orbit, complement or module");
fi;
romR := Comm(romB,romC);; romP := Comm(romV,romR);;
romNorm := h->Product(Elements(h),g->romV^g);;
if not IsOne(romNorm(romD)) or romNorm(Group(romC,romR))<>acW or
   romNorm(Group(romB,romR))<>acZ or romNorm(Group(romB*romC))<>acW*acZ or
   (romV*romB*romC)^4<>acW*acZ or
   Comm(romP,romC)<>acW or Comm(romP,romB)<>acZ or
   AsSet(Orbit(romF,romP))<>Set(Elements(acK),k->romP*k) then
    Error("Unexpected norms or conjugates");
fi;
Print("Eight distinct conjugates in both models; regular dihedral action. ",
      "The coset pK is exactly the F-orbit of p; (vbc)^4=wz.\n");
