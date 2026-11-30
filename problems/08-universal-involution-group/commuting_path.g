F:=FreeGroup("a","b","c","d");;
m:=GeneratorsOfGroup(F);;
rels:=List(m,x->x^2);;
for i in [1..4] do
 for j in [i+1..4] do
  if j=i+1 then Add(rels,(m[i]*m[j])^4);
  else Add(rels,Comm(m[i],m[j])); fi;
 od;
od;
for i in [1,2] do
 Add(rels,Comm(Comm(m[i],m[i+1]),Comm(m[i+1],m[i+2])));
od;
Add(rels,(m[1]*m[3]*m[2]*m[4])^4);
P:=F/rels;;
table:=CosetTable(P,TrivialSubgroup(P));;
Print("Index of trivial subgroup: ",Length(table[1]),"\n");
perm:=Group(List([1,3,5,7],i->PermList(table[i])));;
Print("Permutation image order: ",Size(perm)," and nilpotency class: ",NilpotencyClassOfGroup(perm),"\n");
