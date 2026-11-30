# GAP 4.15.1; run with -r -q --nointeract maximals.g.
SizeScreen([120,24]);;
s := PSL(2,13);;
classes := ConjugacyClassesMaximalSubgroups(s);;
orders := SortedList(List(classes,c -> Size(Representative(c))));;
Print("PSL2(13) order: ",Size(s),"\n");
Print("Exponent: ",Exponent(s),"\n");
Print("Maximal subgroup class orders: ",orders,"\n");
Print("Every maximal subgroup misses 3 or 7: ",
 ForAll(orders,n -> n mod 3 <> 0 or n mod 7 <> 0),"\n");
if Size(s)<>1092 or Exponent(s)<>546 then Error("wrong group"); fi;
if orders<>[12,12,14,78] then Error("unexpected maximal subgroups"); fi;
v4 := SylowSubgroup(s,2);;
if not IsElementaryAbelian(v4) or Size(v4)<>4 then Error("unexpected Sylow 2-subgroup"); fi;
involutions := Filtered(ConjugacyClasses(s),c -> Order(Representative(c))=2);;
haveMate := ForAll(involutions,c -> ForAny(AsList(s),y ->
    Size(Group(Representative(c),y))=Size(s)));;
if not haveMate then Error("missing generating mate"); fi;
Print("Sylow 2-subgroup elementary of order 4; involution classes with a generating mate: ",
      Length(involutions),"\n");
QUIT;
