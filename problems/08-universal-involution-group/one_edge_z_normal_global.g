Read("one_edge_descent.g");;
if not edgeScan.complete or not IsEmpty(edgeScan.defects) then
    Error("Expected an exact admissible model");
fi;
EdgeZNormalGlobal := function(g,m)
    local a,b,c,d,h,z,gens,p,bad;
    a:=m[1]; b:=m[2]; c:=m[3]; d:=m[4];
    h:=Group(a,b,c);
    z:=Comm(Comm(a,c),b);
    gens:=List(AsSSortedList(h),x->Comm(d^x,z));
    p:=Subgroup(g,gens);
    bad:=Number(gens,x->not x^d in p);
    Print("One-edge 2^53 model: |P|=",Size(p),"; elementary abelian ",
        IsElementaryAbelian(p),"; failures ",bad," of ",Length(gens),"\n");
    Print("Marked ca conjugation failure: ",not Comm(d^(c*a),z)^d in p,"\n");
end;;
EdgeZNormalGlobal(edgeCandidate,edgeCandidateMarks);
