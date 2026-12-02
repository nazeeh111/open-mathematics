# Match the common subgroup in two markings of the exact class-two-triple model.
if not IsBound(cfMarks) then Read("class_two_triple.g"); fi;
foSharedY := m -> Comm(Comm(m[2],m[4]),m[3]);;
foSharedV := m -> Iterated([m[1],m[4],m[3],m[4]],Comm);;
foLeft := cfQ;; foRight := cfQ;;
foLeftMarks := ShallowCopy(cfMarks);; foRightMarks := ShallowCopy(cfMarks);;
foProject := function(group,marks,relations)
    local projection;
    if IsTrivial(relations) then return [group,marks]; fi;
    projection := NaturalHomomorphismByNormalSubgroup(group,NormalClosure(group,relations));
    return [Range(projection),List(marks,x->Image(projection,x))];
end;;
foMatch := function()
    local l,r,d,el,er,diagonal,kl,kr,nextLeft,nextRight;
    l := [foLeftMarks[3],foLeftMarks[2],foLeftMarks[1],foSharedV(foLeftMarks)];
    r := [foRightMarks[2],foRightMarks[3],foSharedY(foRightMarks),foRightMarks[1]];
    d := DirectProduct(foLeft,foRight);
    el := Embedding(d,1); er := Embedding(d,2);
    diagonal := Group(List([1..4],i->Image(el,l[i])*Image(er,r[i])));
    kl := Image(Projection(d,1),Intersection(diagonal,Image(el)));
    kr := Image(Projection(d,2),Intersection(diagonal,Image(er)));
    Print("Overlap sizes of left, right, diagonal and two kernels: ",
          List([Group(l),Group(r),diagonal,kl,kr],Size),"\n");
    nextLeft := foProject(foLeft,foLeftMarks,kl);
    nextRight := foProject(foRight,foRightMarks,kr);
    foLeft := nextLeft[1]; foLeftMarks := nextLeft[2];
    foRight := nextRight[1]; foRightMarks := nextRight[2];
end;;
foScanGroup := function(group,marks)
    local scan,next;
    while Length(LowerCentralSeriesOfGroup(group))>4 do
        scan := edgeAffineScan(group,32768);
        if not scan.complete then Error("Incomplete local pair scan"); fi;
        if IsEmpty(scan.defects) then break; fi;
        next := foProject(group,marks,Group(scan.defects));
        group := next[1]; marks := next[2];
    od;
    return [group,marks];
end;;
repeat
    foBefore := [Size(foLeft),Size(foRight)];
    foMatch();
    foNext := foScanGroup(foRight,foRightMarks);;
    foRight := foNext[1];; foRightMarks := foNext[2];;
    if Size(foLeft)<>foBefore[1] then
        foNext := foScanGroup(foLeft,foLeftMarks);;
        foLeft := foNext[1];; foLeftMarks := foNext[2];;
    fi;
until foBefore=[Size(foLeft),Size(foRight)];
foQ := Comm(foRightMarks[1],foRightMarks[3]);;
foFMarks := foRightMarks{[2,4,3]};;
foVModule := NormalClosure(Group(Concatenation([foQ],foFMarks)),Group(foQ));;
if not IsElementaryAbelian(foVModule) then Error("Expected elementary module"); fi;
foCoords := Pcgs(foVModule);;
foEncode := function(x)
    local coeff;
    coeff := ExponentsOfPcElement(foCoords,x);
    return Sum([1..Length(coeff)],i->2^(i-1)*coeff[i]);
end;;
for foTail in ["","1","10","12","102","120","1021"] do
    foElt := foQ;
    for foChar in foTail do foElt:=Comm(foElt,foFMarks[Int([foChar])+1]); od;
    Print("OVERLAP_VECTOR t",foTail," ",foEncode(foElt),"\n");
od;
Print("Final orders of the two upper groups and q-module: ",
      [Size(foLeft),Size(foRight),Size(foVModule)],"\n");
