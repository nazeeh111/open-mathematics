Read("matching_adjacent_admissibility.g");;
if not IsEmpty(G4AdjDefects) or Size(G4AdjAdmissibleCandidate)<>2^18 then
    Error("Expected the exact adjacent model");
fi;
EdgeZNormal := function(g,m)
    local w,u,v,d,h,z,gens,p,bad;
    w:=m[1]; u:=m[2]; v:=m[3]; d:=m[4];
    h:=Group(w,u,v);
    if Size(h)<>16 then Error("Expected C2 x D8"); fi;
    for z in [w,(u*v)^2,w*(u*v)^2] do
        gens:=List(AsSSortedList(h),x->Comm(d^x,z));
        p:=Subgroup(g,gens);
        bad:=Number(gens,x->not x^d in p);
        Print("Local z = independent, derived, independent times derived (successive rows): |P|=",Size(p),
            " ; elementary abelian ",IsElementaryAbelian(p),"; failures ",bad," of ",Length(gens),"\n");
    od;
end;;
EdgeZNormal(G4AdjAdmissibleCandidate,G4AdjLiteralMarks);
