Read("pquot_refined_upper.g");;
mtG:=G4Refined;; mtS:=G4RefinedSeries;;
mtMarks:=List(G4RefinedMarks,x->Image(G4RefinedEpi,x));;
if not IsElementaryAbelian(mtS[5]/mtS[10]) then Error("degree-five offsets must be elementary modulo the top"); fi;
mtZ:=ModuloPcgs(mtS[5],mtS[10]);; mtOut:=ModuloPcgs(mtS[6],mtS[10]);;
if not ForAll(mtZ{[25..Length(mtZ)]},z->z in mtS[6]) or Index(mtS[5],mtS[6])<>2^24 then
    Error("expected weight-five leading coordinates");
fi;
mtX:=Comm(mtMarks[1],mtMarks[2]);; mtBad:=[];;
for mtA in mtMarks do
    mtRows:=List(mtZ,z->List(ExponentsOfPcElement(mtOut,z^mtA*z),n->n*One(GF(2))));
    mtNull:=NullspaceMat(mtRows);
    mtHead:=BaseMat(List(mtNull,v->v{[1..24]}));
    for mtV in mtHead do
        mtP:=Product(mtZ{PositionsProperty(mtV,e->not IsZero(e))},One(mtG));
        mtVal:=Comm(Comm(mtX,mtA),Comm(mtX,mtP));
        if mtVal<>One(mtG) then Add(mtBad,[mtA,mtP,mtVal]); fi;
    od;
    Print("Tail head rank ",Length(mtHead)," cumulative correction failures ",Length(mtBad),"\n");
od;
if Length(mtBad)<>0 then Error("viable marked correction defect"); fi;
