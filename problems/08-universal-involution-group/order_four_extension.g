# Universal admissible group on x^2=g^4=1. The cyclic orbit matching
# argument bounds the ordinary group before any nilpotent computation.
G4MatchTC:=false;;
Read("matching_quotient.g");;
ofF:=FreeGroup("x","g");; ofFG:=GeneratorsOfGroup(ofF);;
ofX:=ofFG[1];; ofG:=ofFG[2];;
ofOrbit:=List([0,2,1,3],i->ofX^(ofG^i));;
ofR:=Concatenation([ofX^2,ofG^4],
    List(G4MatchRels,w->MappedWord(w,G4MatchMarks,ofOrbit)));;
ofP:=ofF/ofR;;
ofEpi:=EpimorphismQuotientSystem(PQuotient(ofP,2,20,4096,"combinatorial"));;
ofGroup:=Image(ofEpi);;
ofMarks:=List(GeneratorsOfGroup(ofP),x->Image(ofEpi,x));;
Print("Upper order ",Size(ofGroup),", product order ",Order(Product(ofMarks)),"\n");
ofScan:=function(g)
    local invs,cc,i,c,y,bad,checks,defects;
    cc:=Filtered(ConjugacyClasses(g),c->Order(Representative(c))=2);
    invs:=Concatenation(List(cc,AsList));
    checks:=0;
    defects:=[];
    for c in cc do
        i:=Representative(c);
        for y in invs do
            checks:=checks+1;
            bad:=(i*y)^4;
            if bad<>One(g) then AddSet(defects,bad); fi;
        od;
    od;
    Print("Checked ",Length(cc)," classes, ",Length(invs)," involutions, ",
        checks," pairs and ",Length(defects)," distinct defects.\n");
    return defects;
end;;
ofQuot:=fail;;
while true do
    ofDef:=ofScan(ofGroup);
    if IsEmpty(ofDef) then break; fi;
    ofQuot:=NaturalHomomorphismByNormalSubgroup(ofGroup,NormalClosure(ofGroup,Subgroup(ofGroup,ofDef)));
    ofMarks:=List(ofMarks,x->Image(ofQuot,x)); ofGroup:=Range(ofQuot);
    Print("Next order ",Size(ofGroup),"\n");
od;
Print("Admissible order ",Size(ofGroup),", class ",NilpotencyClassOfGroup(ofGroup),
    ", product order ",Order(Product(ofMarks)),", exponent ",Exponent(ofGroup),"\n");

ofA:=NormalClosure(ofGroup,Subgroup(ofGroup,[ofMarks[1]]));;
if Size(ofGroup)<>4096 or NilpotencyClassOfGroup(ofGroup)<>8 or
   Order(Product(ofMarks))<>16 or Exponent(ofGroup)<>16 or
   Size(ofA)<>1024 or NilpotencyClassOfGroup(ofA)<>3 or Exponent(ofA)<>4 then
    Error("order-four orbit certificate failed");
fi;
Print("Orbit subgroup: order 1024, class three, exponent four.\n");
# A marked subgroup with nontrivial (gx)^4 has one of these sections.
ofFourth:=Product(ofMarks)^4;;
ofSurvive:=Filtered(NormalSubgroups(ofGroup),n->not ofFourth in n);;
ofMaximal:=Filtered(ofSurvive,n->not ForAny(ofSurvive,
    m->Size(m)>Size(n) and IsSubgroup(m,n)));;
ofSections:=SortedList(List(ofMaximal,n->IdGroup(ofGroup/n)));;
if ofSections<>[[16,7],[16,8],[32,11],[64,32]] then Error("unexpected minimal sections"); fi;
Print("Minimal quotient sections retaining the fourth power: ",ofSections,"\n");
