LoadPackage("smallgrp");;
CharacteristicFactors := function(e,g)
  local pc, m, field;
  pc := Pcgs(e);
  field := GF(2);
  m := List(pc,v->ExponentsOfPcElement(pc,v^g))*One(field);
  return Factors(CharacteristicPolynomial(field,field,m));
end;;
for id in [261,262] do
  k := SmallGroup(64,id);;
  submaximal := Filtered(AsList(k),x->Order(x)<=2);;
  Print(id," ",StructureDescription(k),", submaximal elements form group: ",
        Size(Group(submaximal))=Size(submaximal),"\n");
  if Size(Group(submaximal))=Size(submaximal) then continue; fi;
  aut := AutomorphismGroup(k);;
  out := aut / InnerAutomorphismsAutomorphismGroup(aut);;
  o2 := PCore(out,2);;
  Print("O2 order ",Size(o2)," and quotient order ",Size(out/o2),
        ", quotient simple: ",IsSimpleGroup(out/o2),"\n");
  es := Filtered(MaximalSubgroupClassReps(o2),e->Size(e)=512 and IsElementaryAbelian(e));;
  Print("Elementary abelian subgroups of order 512 in O2: ",Length(es),"\n");
  s7 := SylowSubgroup(out,7);;
  Print("Sylow seven order ",Size(s7),"\n");
  g := GeneratorsOfGroup(s7)[1];;
  for e in es do
    if e^g<>e then continue; fi;
    Print("Characteristic factors at order seven: ",
      CharacteristicFactors(e,g),"\n");
  od;
od;
QUIT;
