# An ordinary implication from the exact adjacent-pair model, and its effect
# on the genuine right subgroup. Run in the problem directory with ANUPQ.
if not IsBound(G4AdjLiteralMarks) then Read("matching_adjacent_admissibility.g"); fi;
acAdj := G4AdjLiteralMarks;;
if Size(Group(acAdj))<>2^18 or
   not IsOne(Comm(acAdj[1],Iterated(acAdj{[2,4,3,4]},Comm))) then
    Error("Adjacent-group implication failed");
fi;
if not IsBound(foRightMarks) then Read("first_obstruction_overlap.g"); fi;
if not IsBound(FAData) then Read("finite_amalgam_factors.g"); fi;
acGroup := foRight;; acMarks := foRightMarks;;
acSteps := [];;
repeat
    acA := acMarks[2]; acY := Iterated(acMarks{[2,4,3]},Comm);
    acC := Centralizer(acGroup,Group(acA,acY));
    acSq := Filtered(Elements(acC),t->IsOne(t^2));
    acValues := Set(List(acSq,t->Comm(acMarks[1],t)));
    acN := NormalClosure(acGroup,Subgroup(acGroup,acValues));
    Add(acSteps,[Size(acC),Length(acSq),Size(acN)]);
    if not IsTrivial(acN) then
        acProjection := NaturalHomomorphismByNormalSubgroup(acGroup,acN);
        acMarks := List(acMarks,x->Image(acProjection,x));
        acGroup := Range(acProjection);
    fi;
until IsTrivial(acN);
if acSteps<>[[16384,3840,64],[16384,7680,2],[8192,6144,1]] or
   Size(acGroup)<>2^18 then Error("Unexpected centralizer descent"); fi;
Read("edge_affine_scan.g");;
acScan := edgeAffineScan(acGroup,32768);;
if not acScan.complete or not IsEmpty(acScan.defects) then Error("Pair check failed"); fi;

acB := PcGroupCode(FAData[2][1],FAData[2][2]);;
acBM := List(FAData[2][3],r->PcElementByExponentsNC(Pcgs(acB),r));;
acWitness := Product(acBM{[3,4,1,4,3]});;
acBW := Iterated(acBM{[1,3,4,3]},Comm);;
if IsOne(acBW) or not IsOne(acWitness^2) or not IsOne(Comm(acWitness,acBM[2])) or
   not IsOne(Comm(acWitness,Iterated(acBM{[2,4,3]},Comm))) or
   Comm(acWitness,acBM[1])<>acBW then Error("Selected-factor contradiction failed"); fi;

acP := NaturalHomomorphismByNormalSubgroup(acB,Group(acBW));;
acToBase := GroupHomomorphismByImages(acGroup,Range(acP),acMarks,List(acBM,x->Image(acP,x)));;
if acToBase=fail or not IsSurjective(acToBase) then Error("Bad base marking"); fi;
acK := Kernel(acToBase);;
acW := Iterated(acMarks{[1,3,4,3]},Comm);;
acZ := Iterated(acMarks{[1,4,3,4]},Comm);;
if Size(acK)<>4 or acK<>Group(acW,acZ) or not IsElementaryAbelian(acK) or
   not IsSubgroup(Centre(acGroup),acK) then Error("Unexpected remaining kernel"); fi;
acMid := Filtered(AllSubgroups(acK),h->Size(h)=2);;
if Number(acMid,h->not acW in h)<>2 then Error("Unexpected double-cover count"); fi;
acI := Group(acMarks[2],acMarks[3],Iterated(acMarks{[2,4,3]},Comm),acMarks[1]);;
acSquare := Filtered(Elements(acGroup),t->IsOne(t^2));;
acCount := function()
    local total,cl,x,tg;
    total:=0;
    for cl in ConjugacyClasses(acI) do
        x:=Representative(cl);
        if Order(x)=2 then
            tg:=Intersection(Elements(acI),Set(List(acSquare,t->x^t)));
            total:=total+Size(cl)*(Length(tg)-1);
        fi;
    od;
    return total;
end;;
if Size(acI)<>128 or Size(Image(acToBase,acI))<>128 or acCount()<>200 then
    Error("Unexpected conjugation count");
fi;
Print("Centralizer descent ",acSteps,"; remaining kernel C2 x C2; two central ",
      "double covers preserve w. Selected B violates the implication. ",
      "All 200 transfers lift.\n");
acQ := Comm(acMarks[1],acMarks[3]);;
acF := Group(acMarks{[2,3,4]});;
acOrbit := AsSet(Orbit(acF,acQ));; acV := Group(acOrbit);;
if Length(acOrbit)<>4 or Size(acV)<>8 or not IsElementaryAbelian(acV) or
   Intersection(acK,acV)<>Group(acW) or Size(Image(acToBase,acV))<>4 or
   Length(Orbit(Image(acToBase,acF),Image(acToBase,acQ)))<>2 then
    Error("Unexpected q-module or q-orbit");
fi;
Print("The q-module kernel in the right upper group is precisely <w>.\n");
