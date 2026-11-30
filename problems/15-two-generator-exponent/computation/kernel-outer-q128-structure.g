LoadPackage("smallgrp");;
for id in [2305,2324] do
  k := SmallGroup(128,id);;
  aut := AutomorphismGroup(k);;
  out := aut / InnerAutomorphismsAutomorphismGroup(aut);;
  o2 := PCore(out,2);;
  proj := NaturalHomomorphismByNormalSubgroup(out,o2);;
  q := Image(proj);;
  if id=2305 then
    target := SymmetricGroup(6);;
  else
    target := DirectProduct(SymmetricGroup(5),SymmetricGroup(3));;
  fi;
  Print(id," O2 order ",Size(o2),", outer quotient isomorphism: ",
        IsomorphismGroups(q,target)<>fail,", Sylow five order ",
        Size(SylowSubgroup(out,5)),"\n");
  if id=2324 then
    qdd := DerivedSubgroup(DerivedSubgroup(q));;
    s3 := SylowSubgroup(PreImage(proj,qdd),3);;
    Print("O2 elementary ",IsElementaryAbelian(o2),", second derived order ",
          Size(qdd),", Sylow three order ",Size(s3),", fixed points ",
          Size(Centralizer(o2,GeneratorsOfGroup(s3)[1])),"\n");
  fi;
od;
QUIT;
