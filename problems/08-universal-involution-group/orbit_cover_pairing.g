# Verify the orbit subgroup and its commutator pairing in the marked double covers.
if not IsBound(fbProjection) then Read("build_finite_amalgam.g"); fi;
ocOrbit := NormalClosure(foRight,Group(foRightMarks[1]));;
ocDerived := DerivedSubgroup(ocOrbit);;
if Size(ocOrbit)<>2^14 or not IsElementaryAbelian(ocDerived) or Size(ocDerived)<>4 or
   not IsSubgroup(Centre(ocOrbit),ocDerived) or not IsSubgroup(fbKernel,ocDerived) then
    Error("Unexpected orbit subgroup in the right upper group");
fi;
ocLine := Image(fbProjection,ocDerived);;
ocW := Image(fbProjection,fbFirst);;
if Size(ocLine)<>2 or ocW in ocLine then Error("Expected independent directions"); fi;
ocRows := List([[1],[1,3],[1,4],[1,3,4],[1,4,3]],t->Iterated(foRightMarks{t},Comm));;
ocBase := Image(fbEpi,ocOrbit);;
if Size(ocBase)<>32 or not IsElementaryAbelian(ocBase) or
   Group(List(ocRows,x->Image(fbEpi,x)))<>ocBase or
   not ForAll(ocRows,x->IsOne(x^2)) then Error("Unexpected basis or squares"); fi;
ocPairs := Filtered(Combinations([1..5],2),p->
    not IsOne(Image(fbProjection,Comm(ocRows[p[1]],ocRows[p[2]]))));;
if ocPairs<>[[1,4],[1,5],[2,3]] then Error("Unexpected alternating form"); fi;
ocKeeping := Filtered(fbSpaces,h->not ocW in h);;
if Length(ocKeeping)<>16 or Number(ocKeeping,h->IsSubgroup(h,ocLine))<>8 then
    Error("Unexpected split among the marked covers");
fi;
Print("Orbit order 2^14, central derived subgroup of order 4 in R.\n",
      "Eight abelian and eight nonabelian orbit subgroups among the 16 covers.\n",
      "Nonzero pairings above the diagonal: (1,4), (1,5), (2,3).\n");
