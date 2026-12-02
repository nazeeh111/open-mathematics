TestMaximalAction := function(id)
  local c,f,d,cf,possible,top;
  c:=SmallGroup(32,id);
  f:=FrattiniSubgroup(c);
  d:=DerivedSubgroup(c);
  cf:=Centralizer(c,f);
  top:=Filtered(AsList(cf),x->Order(x)=8);
  possible:=Number(top,x->not IsSubgroup(cf,Centralizer(c,x^2)));
  Print(id," ",Size(c)/Size(cf)," ",Length(top)," ",possible,"\n");
end;;
for id in [11,15,42,43,44] do TestMaximalAction(id); od;
QUIT;
