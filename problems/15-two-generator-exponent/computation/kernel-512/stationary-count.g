# The rows count amalgamations up to automorphisms of the fixed factor.
StationaryCounts := function()
  local counts,id,c,z,f,centInv,r,embeddings,count,row,tested,i,invs;
  counts := List([0..2],j->[0,0,0,0,0,0]);;
for id in [1..NumberSmallGroups(32)] do
  c := SmallGroup(32,id);;
  z := Centre(c);;
  f := FrattiniSubgroup(c);;
  centInv := Filtered(AsList(z),x->Order(x)=2);;
  for r in [0..2] do
    if r=0 and IsAbelian(c) then continue; fi;
    embeddings := Filtered(Tuples(centInv,r),u->Size(Group(u,One(c)))=2^r);;
    if IsEmpty(embeddings) then continue; fi;
    count := Length(OrbitsDomain(AutomorphismGroup(c),embeddings,
                            {u,g}->List(u,x->Image(g,x))));;
    row := counts[r+1];;
    row[1] := row[1]+count;;
    tested := z;;
    if r=0 then tested := Intersection(z,f); fi;
    if Number(AsList(tested),x->Order(x)=2)>=3 then
      row[2] := row[2]+count;
    elif not IsCyclic(c/Centralizer(c,f)) then
      row[3] := row[3]+count;
    elif (r=0 and Exponent(DerivedSubgroup(c))>2) or
         (r=0 and not IsAbelian(c/z)) or NilpotencyClassOfGroup(c)>3 then
      row[4] := row[4]+count;
    elif (r=0 and Exponent(z)=2 and Size(c/z)<=4) or
         (r=0 and Exponent(c)>=8 and
          Exponent(Group(Filtered(AsList(c),x->Order(x)<=2),One(c)))=2) or
         (r=0 and Size(z)=2 and NilpotencyClassOfGroup(c)=2) or
         (r=1 and NilpotencyClassOfGroup(c)<=2) then
      row[5] := row[5]+count;
    else
      row[6] := row[6]+count;
      Print("retained ",r," ",id," ",count," ",AbelianInvariants(z)," ",NilpotencyClassOfGroup(c)," ",Exponent(c),"\n");
    fi;
  od;
od;
Print("factor  total  central-line  cyclic-action  central-quotient  other  pending\n");;
for i in [1..3] do Print([16,32,64][i]," ",counts[i],"\n"); od;
end;;
StationaryCounts();
QUIT;
