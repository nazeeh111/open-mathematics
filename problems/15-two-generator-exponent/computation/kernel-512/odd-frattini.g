# Use the order formula rather than enumerate GL(8,2).
ambient := Product([0..7],i->2^8-2^i);;
sylow3 := 3^PValuation(ambient,3);;
sylow5 := 5^PValuation(ambient,5);;
if [sylow3,sylow5]<>[243,25] then Error("incorrect prime parts"); fi;
# Four copies of GL(2,2) acting on four triples of nonzero plane vectors.
w := WreathProduct(SymmetricGroup(3),SymmetricGroup(4));;
t := PCore(w,3);;
s := SylowSubgroup(w,3);;
if Size(w)<>6^4*24 or not IsSolvableGroup(w) or Size(t)<>81 or
   not IsElementaryAbelian(t) or Size(s)<>243 or not IsSubgroup(s,t) then
  Error("incorrect wreath structure");
fi;
outside := Difference(AsList(s),AsList(t));;
sizes := Set(outside,x->Size(Centralizer(t,x)));;
if sizes<>[9] then Error("wrong fixed rank on torus"); fi;
Print("GL(8,2) prime parts ",sylow3," and ",sylow5,
      "; torus order ",Size(t),"; outside centralizers ",sizes,"\n");
QUIT;
