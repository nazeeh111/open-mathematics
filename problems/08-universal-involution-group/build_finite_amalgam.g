# Enumerate the central double covers between the right upper group and its image in M.
if not IsBound(foVModule) then Read("first_obstruction_overlap.g"); fi;
fbImages := [Iterated(cfAmbientMarks{[1,2,3,4,1,4]},Comm),
             cfAmbientMarks[1],cfAmbientMarks[3],cfAmbientMarks[2]];;
fbEpi := GroupHomomorphismByImages(foRight,Group(fbImages),foRightMarks,fbImages);;
fbKernel := Kernel(fbEpi);;
fbCoin := ClosureGroup(CommutatorSubgroup(fbKernel,foRight),FrattiniSubgroup(fbKernel));;
if not IsElementaryAbelian(fbKernel) or Size(fbKernel)<>512 or Index(fbKernel,fbCoin)<>32 then
    Error("Unexpected kernel or coinvariants");
fi;
fbProjection := NaturalHomomorphismByNormalSubgroup(fbKernel,fbCoin);;
fbSpaces := Filtered(AllSubgroups(Range(fbProjection)),h->Index(Range(fbProjection),h)=2);;
fbFirst := Iterated(foRightMarks{[1,3,4,3]},Comm);;
fbValid := 0;; fbWitnesses := 0;;
for fbSpace in fbSpaces do
    fbSubgroup := PreImage(fbProjection,fbSpace);
    fbCover := NaturalHomomorphismByNormalSubgroup(foRight,fbSubgroup);
    fbScan := edgeAffineScan(Range(fbCover),32768);
    if not fbScan.complete then Error("Incomplete scan"); fi;
    if IsEmpty(fbScan.defects) then
        fbValid := fbValid+1;
        if not fbFirst in fbSubgroup then
            fbWitnesses := fbWitnesses+1;
            if fbWitnesses=1 then fbSelected := fbCover; fi;
        fi;
    fi;
od;
if fbValid<>31 or fbWitnesses<>16 then Error("Unexpected double-cover counts"); fi;
Print("31 admissible central double covers; 16 preserve the first defect\n");

# Optional export to a caller-selected path. Validate marking preservation
# by round trip before writing the two compact polycyclic group codes.
fbEncode := function(g,m)
    local code,rows,h,hm,iso;
    code := CodePcGroup(g);
    rows := List(m,x->ExponentsOfPcElement(Pcgs(g),x));
    h := PcGroupCode(code,Size(g));
    hm := List(rows,r->PcElementByExponentsNC(Pcgs(h),r));
    iso := GroupHomomorphismByImages(g,h,m,hm);
    if iso=fail or not IsBijective(iso) then Error("Marked round trip failed"); fi;
    return [code,Size(g),rows];
end;;
if IsBound(FAOutput) then
    fbLM := [cfAmbientY,cfAmbientMarks[3],cfAmbientMarks[1],cfAmbientMarks[4]];
    fbRM := List(foRightMarks,x->Image(fbSelected,x));
    PrintTo(FAOutput,"FAData := [",fbEncode(Group(fbLM),fbLM),",",
            fbEncode(Range(fbSelected),fbRM),"];;\n");
fi;
