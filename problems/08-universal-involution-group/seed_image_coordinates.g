Read("pquot_refined_upper.g");;
Read("upper_central_automorphic_bases.g");;
Read(SFFile);;
siMarks:=List(G4RefinedMarks,x->Image(G4RefinedEpi,x));;
siPc:=Pcgs(G4RefinedSeries[6]);;
if Length(siPc)<>208 or not IsElementaryAbelian(G4RefinedSeries[6]) then Error("incorrect image space"); fi;
siWord:=function(w)
    local x,i;
    x:=siMarks[w[1]]; for i in w{[2..Length(w)]} do x:=Comm(x,siMarks[i]); od;
    return x;
end;;
siPrint:=function(tag,w)
    local x,row,i;
    x:=siWord(w); row:=ExponentsOfPcElement(siPc,x);
    Print(tag," ",List(w,t->CharInt(IntChar('0')+t-1))," ",
          Sum([1..Length(row)],i->row[i]*2^(i-1)),"\n");
end;;
siSeen:=NewDictionary([],true);;
for siI in [1..Length(UAAutomorphicBasis)] do
    siEntry:=UAAutomorphicBasis[siI];
    siArgs:=List(siEntry[2],p->Product(siMarks{p},One(G4Refined)));
    siTerms:=siArgs{siEntry[1]}; siX:=siTerms[1];
    for siJ in [2..Length(siTerms)] do siX:=Comm(siX,siTerms[siJ]); od;
    siRow:=ExponentsOfPcElement(siPc,siX);
    Print("BASIS B",siI," ",Sum([1..Length(siRow)],i->siRow[i]*2^(i-1)),"\n");
od;
for siWordCode in SFWords do
    siW:=List(siWordCode,c->IntChar(c)-IntChar('0')+1);
    if Length(siW)>5 then
        for siP in Arrangements([1..4],4) do
            siV:=siP{siW};
            if LookupDictionary(siSeen,siV)=fail then
                AddDictionary(siSeen,siV,true);siPrint("TERM",siV);
            fi;
        od;
    fi;
od;
