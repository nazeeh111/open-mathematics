# Check actual involutions in the finite cover over the gamma_6 layer.
# The tested lifts are cover involutions. No square-one lift to G4 is
# assumed. A failure restricts admissible quotients of this cover.
#
# With r=xy and c=w^y, (xwy)^4=(rc)^4=r^4 times the trace of c
# under conjugation by r on the abelian layer. Once the baseline is
# checked, testing a basis of C_W(x) suffices for all such lifts.
# Verified rank of W: 208. The distinct-mark phase checks 2016 values
# and the template phase checks another 20160. Neither finds a defect.
#
# GAP with ANUPQ, from this directory:
# gap -q -b -T -c 'Read("pquot_top_lifts.g"); ForceQuitGap(0);'
Read("pquot_refined_upper.g");;
G4TopAmbient := G4Refined;;
G4TopMarks := List(G4RefinedMarks,x->Image(G4RefinedEpi,x));;
G4TopId := One(G4TopAmbient);;
G4TopLayer := LowerCentralSeriesOfGroup(G4TopAmbient)[6];;
if not IsElementaryAbelian(G4TopLayer) then
    Error("The top layer must be elementary abelian");
fi;
G4TopPC := Pcgs(G4TopLayer);;
Print("Elementary gamma_6 rank: ",Length(G4TopPC),"\n");

G4TopTemplates := [ [1,2,1,2,3,1,2,1,3,2,3],
                    [1,2,3,1,2,1,3,1,3,2,3] ];;
G4TopWitnesses := ShallowCopy(G4TopMarks);;
for G4TopIndices in Combinations([1..4],3) do
    for G4TopWord in G4TopTemplates do
        G4TopValue := Product(G4TopMarks{G4TopIndices{G4TopWord}},G4TopId);
        if G4TopValue^2<>G4TopId then Error("Template image must be square-one"); fi;
        if not G4TopValue in G4TopWitnesses then Add(G4TopWitnesses,G4TopValue); fi;
    od;
od;
G4TopDefects := [];;
G4TopFailure := fail;;

G4TopTest := function(firsts, seconds, skipOld)
    local i, j, x, y, rows, v, w, basis, checks, failures, baseline, out, parity;
    checks := 0;
    failures := 0;
    for i in firsts do
        x := G4TopWitnesses[i];
        rows := List(G4TopPC,w->List(ExponentsOfPcElement(G4TopPC,w^x*w),
                                    entry->entry*One(GF(2))));
        basis := List(NullspaceMat(rows),v->PcElementByExponentsNC(G4TopPC,List(v,Int)));
        for j in seconds do
            if i=j or (skipOld and i<=4 and j<=4) then continue; fi;
            y := G4TopWitnesses[j];
            baseline := (x*y)^4;
            checks := checks+1;
            if baseline<>G4TopId then AddSet(G4TopDefects,baseline); fi;
            for w in basis do
                out := (x*w*y)^4;
                checks := checks+1;
                if out<>G4TopId then
                    failures := failures+1;
                    AddSet(G4TopDefects,out);
                    if G4TopFailure=fail then
                        G4TopFailure := [i,j,ExponentsOfPcElement(G4TopPC,w)];
                        Print("First failed cover lift: ",G4TopFailure,"\n");
                    fi;
                fi;
            od;
        od;
    od;
    Print("Cover checks: ",checks,", nonidentity lifted fourth powers: ",failures,
          ", total distinct defects: ",Length(G4TopDefects),"\n");
end;;
G4TopTest([1..4],[1..4],false);
G4TopTest([1..Length(G4TopWitnesses)],[1..Length(G4TopWitnesses)],true);
G4TopClosure := NormalClosure(G4TopAmbient,Subgroup(G4TopAmbient,G4TopDefects));;
Print("Admissible cover quotient after top lifts: at most 2^",
      LogInt(Size(G4TopAmbient/G4TopClosure),2),"\n");
