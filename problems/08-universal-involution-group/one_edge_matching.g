# Test the centrality reduction in the independently verified matching model.
Read("matching_admissibility.g");;
# Images in the natural 2-quotient epimorphism, in marking order.
edgeMap := EpimorphismQuotientSystem(
    PQuotient(G4MatchPresentation,2,G4MatchClass,1024,"combinatorial"));;
edgeMarks := List(GeneratorsOfGroup(G4MatchPresentation),w->Image(edgeMap,w));;
a:=edgeMarks[1];; b:=edgeMarks[2];; c:=edgeMarks[3];; d:=edgeMarks[4];;
H:=Group(a,b,c);;
z:=Comm(Comm(a,c),b);;
if Size(H)<>64 or Centre(H)<>Group(z) or Order(z)<>2 then
    Error("Unexpected marked triple");
fi;
k:=d*d^z;;
for h in [a,b,c,a*b,a*c,b*c,a*b*c] do
    Print(Comm(k,d^h)=One(H)," ");
od;
Print("\n");
bad:=Filtered(AsSSortedList(H),h->Comm(k,d^h)<>One(H));;
Print("Noncommuting witnesses: ",Length(bad)," of ",Size(H),"\n");
# Search the matching model for local C2 x D8 configurations with an
# independent central involution. These need not come from the marked UT4.
u:=a;; v:=c;; rot:=u*v;; squareRot:=rot^2;;
p:=Range(edgeMap);;
ones:=Filtered(AsSSortedList(p),w->w^2=One(p));;
zs:=Filtered(ones,w->w<>One(p) and w<>squareRot and w*u=u*w and w*v=v*w);;
ds:=Filtered(ones,w->u*w<>w*u and v*w<>w*v);;
Print("Independent central involutions: ",Length(zs),
      "; involutions not commuting with either reflection: ",Length(ds),"\n");
obstruction:=fail;;
for zz in zs do
    for dd in ds do
        if Comm(dd*dd^zz,dd^rot)<>One(p) then
            obstruction:=[zz,dd];;
            break;
        fi;
    od;
    if obstruction<>fail then break; fi;
od;
Print("Local obstruction: ",obstruction,"\n");
