# Inspect the binary four-dimensional complement through GL(4,2) = A8.
lin := GL(4,2);;
iso := IsomorphismPermGroup(lin);;
classes := ConjugacyClassesSubgroups(Image(iso));;
orders := [];;
for cl in classes do
  h := Representative(cl);;
  if Size(h) mod 15<>0 and not IsSolvableGroup(h) then
    mats := List(GeneratorsOfGroup(h),x->PreImagesRepresentative(iso,x));;
    if MTX.IsIrreducible(GModuleByMats(mats,GF(2))) then Add(orders,Size(h)); fi;
  fi;
od;
Print("irreducible nonsoluble orders missing 3 or 5: ",SortedList(orders),"\n");
if not IsEmpty(orders) then Error("unexpected complement"); fi;
small := Filtered([1..73],n->ForAny(AllSmallGroups(n),g->not IsSolvableGroup(g)));;
if small<>[60] then Error("unexpected order"); fi;
Print("nonsoluble orders through 73: ",small,"\n");
QUIT;
