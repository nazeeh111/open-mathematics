k:=DirectProduct(ElementaryAbelianGroup(16),SmallGroup(32,48));;
z:=Centre(k);;
c:=DerivedSubgroup(k);;
h:=Group(Filtered(AsList(z),x->Order(x)<=2));;
if AbelianInvariants(z)<>[2,2,2,2,2,4] or
   Group(List(AsList(z),x->x^2))<>c or
   FrattiniSubgroup(k)<>c or Size(c)<>2 or
   not IsElementaryAbelian(k/h) or Size(k/h)<>8 or Size(z/h)<>2 then
  Error("last kernel structure");
fi;
Print("order ",Size(k),"; exponent ",Exponent(k),"; center ",AbelianInvariants(z),
      "; Frattini and derived order ",Size(c),"; elementary quotient order ",Size(k/h),"\n");
QUIT;
