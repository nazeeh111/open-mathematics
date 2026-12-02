# Check which projected transfers already admit a square-one witness in R.
if not IsBound(ofLift) then Read("overlap_fusion.g"); fi;
if not IsBound(foRightMarks) then Read("first_obstruction_overlap.g"); fi;
ouM := foRightMarks;;
ouJ := Group(ouM[2],ouM[3],Iterated(ouM{[2,4,3]},Comm),ouM[1]);;
ouMap := GroupHomomorphismByImages(foRight,Range(ofMap),ouM,List(ofRM,x->Image(ofMap,x)));;
if ouMap=fail or not IsSurjective(ouMap) or Size(ouJ)<>128 or Size(Image(ouMap,ouJ))<>128 then
    Error("Incompatible upper or lower marking");
fi;
ouLower := Image(ouMap,ouJ);;
ouSq := Filtered(Elements(Range(ofMap)),t->IsOne(t^2));;
ouLayer := First(LowerCentralSeriesOfGroup(foRight),IsElementaryAbelian);;
ouKnown := ofFree(ouJ,Group(ouM{[2,3,4]}));;
ouMissing := 0;;
ouCheck := function(cl)
    local x,base,allowed,y;
    x := Representative(cl); base := Image(ouMap,x); allowed := Set(List(ouSq,t->base^t));
    for y in Elements(ouJ) do
        if x<>y and Image(ouMap,y) in allowed and not [x,y] in ouKnown then
            if ofLift(foRight,ouLayer,[[x,y]])<>fail then Error("Unexpected upper lift"); fi;
            ouMissing := ouMissing+Size(cl);
        fi;
    od;
end;;
for ouClass in ConjugacyClasses(ouJ) do
    if Order(Representative(ouClass))=2 then ouCheck(ouClass); fi;
od;
if Length(ouKnown)<>162 or ouMissing<>38 then Error("Unexpected upper count"); fi;
Print("Exactly 38 of the 200 projected pairs lack a square-one transporter in R.\n");
