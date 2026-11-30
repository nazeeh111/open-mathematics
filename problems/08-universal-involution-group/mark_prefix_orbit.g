# Changes of first mark fixing the other three, in class four.
G4Class:=4;; G4Method:="anupq";; G4ExpectedLogOrder:=36;;
Read("pquot_upper.g");;
mpG:=G4Q;; mpM:=List(GeneratorsOfGroup(G4Presentation),x->Image(G4Epi,x));;
mpC:=LowerCentralSeriesOfGroup(mpG);; mpPC:=Pcgs(mpC[3]);;
mpCoor:=x->List(ExponentsOfPcElement(mpPC,x),b->b*One(GF(2)));;
mpSubsets:=Combinations([2..4]);;
mpT:=List(mpSubsets,l->Product(mpM{l},One(mpG)));;
mpA:=mpM[1];; mpOrbit:=List(mpT,h->mpA^h);;
mpW:=[[2,1,2],[3,1,3],[1,2,3,1,3,2,1],[1,2,1,2,3,2,3,1,3,2,3],
       [1,2,3,1,2,3,1,2,3,2,3]];;
mpU:=One(mpG);;
mpBasis:=[];; mpGenerators:=[];;
for mpIdx in [1..Length(mpT)] do
    for mpPair in Arrangements([2,3,4],2) do
        mpTuple:=Concatenation([mpOrbit[mpIdx]],mpM{mpPair});
        for mpWord in mpW do
            mpU:=Product(mpTuple{mpWord});
            mpJ:=PositionProperty(mpOrbit,x->x*mpU in mpC[3]);
            mpTranslation:=mpA*mpU^(mpT[mpJ]^-1);
            mpRow:=mpCoor(mpTranslation);
            if RankMat(Concatenation(mpBasis,[mpRow]))>Length(mpBasis) then
                Add(mpBasis,mpRow); Add(mpGenerators,[mpIdx,mpPair,mpWord,mpJ]);
            fi;
        od;
    od;
od;
Print("Normalized first-mark translation dimension ",Length(mpBasis)," in ",Length(mpPC)," coordinates\n");
if Length(mpBasis)<>14 then Error("expected fourteen independent translations"); fi;
