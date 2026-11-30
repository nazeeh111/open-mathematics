G4Class:=8;; G4Method:="anupq";; G4ExpectedLogOrder:=224;;
Read("pquot_upper.g");;
m:=List(GeneratorsOfGroup(G4Presentation),x->Image(G4Epi,x));;
p:=Comm(m[1],m[2]);;
pool:=[ [One(G4Q),[]] ];;
hits:=[];;
for length in [1..10] do
 next:=[];
 for x in pool do for i in [1..4] do
  if IsEmpty(x[2]) or Last(x[2])<>i then
   y:=x[1]*m[i];; word:=Concatenation(x[2],[i]);;
   Add(next,[y,word]);
   v:=p^y;;
   if not IsOne(Comm(p,v)) then
    for z in hits do
     if not IsOne(Comm(z[1],v)) then
      Print("Pairwise noncommuting conjugates: ",z[2]," ",word,"\n");
      ForceQuitGap(0);
     fi;
    od;
    Add(hits,[v,word]);
   fi;
  fi;
 od; od;
 pool:=next;
od;
