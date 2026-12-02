# Test the mixed substitutions on the full five-dimensional central kernel.
if not IsBound(foVModule) then Read("first_obstruction_overlap.g"); fi;
Read("first_obstruction_substitutions.g");;
csLeft := [foLeftMarks[3],foLeftMarks[2],foLeftMarks[1],foSharedV(foLeftMarks)];;
csRight := [foRightMarks[2],foRightMarks[3],foSharedY(foRightMarks),foRightMarks[1]];;
csBridge := GroupHomomorphismByImages(Group(csLeft),Group(csRight),csLeft,csRight);;
if csBridge=fail or not IsBijective(csBridge) then Error("Shared subgroup mismatch"); fi;
csF := Group(foRightMarks{[2,3,4]});;
csChoices := Filtered(Elements(csF),x->x^2=One(csF));;
csPatterns := [];;
csCollect := function(triple)
    local y,a,c,ys,as,cs,images,v,b;
    y:=emH[triple[1]]; a:=emH[triple[2]]; c:=emH[triple[3]];
    ys:=Image(csBridge,y); as:=Image(csBridge,a); cs:=Image(csBridge,c);
    images:=Set(List(emLifts,z->Iterated([y,z,a,z],Comm)));
    for v in images do
        if v in Group(csLeft) and not v in emH then
            for b in csChoices do
                if Comm(Comm(as,b),cs)=ys then AddSet(csPatterns,[Image(csBridge,v),as,cs,b]); fi;
            od;
        fi;
    od;
end;;
for csTriple in endoCases do csCollect(csTriple); od;
csImages := [Iterated(cfAmbientMarks{[1,2,3,4,1,4]},Comm),
             cfAmbientMarks[1],cfAmbientMarks[3],cfAmbientMarks[2]];;
csMap := GroupHomomorphismByImages(foRight,Group(csImages),foRightMarks,csImages);;
csK := Kernel(csMap);;
if not IsElementaryAbelian(csK) then Error("Expected elementary kernel"); fi;
csProjection := NaturalHomomorphismByNormalSubgroup(foRight,CommutatorSubgroup(csK,foRight));;
csCentral := Range(csProjection);; csBasis := GeneratorsOfGroup(Image(csProjection,csK));;
csMarks := List(foRightMarks,x->Image(csProjection,x));;
csPatterns := Set(List(csPatterns,p->List(p,x->Image(csProjection,x))));;
if Length(csPatterns)<>1024 or Size(Group(csBasis))<>32 then Error("Unexpected size"); fi;
for csPattern in csPatterns do
    csEndo := GroupHomomorphismByImages(csCentral,csCentral,csMarks,csPattern);
    if csEndo=fail or not ForAll(csBasis,x->Image(csEndo,x)=x) then
        Error("Substitution does not fix the kernel pointwise");
    fi;
od;
Print("All 1,024 substitution maps fix the five-dimensional central kernel pointwise.\n");
