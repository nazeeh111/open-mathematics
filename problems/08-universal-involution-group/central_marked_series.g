Read("pquot_refined_upper.g");;
msG:=G4Refined;;
msMarks:=List(G4RefinedMarks,x->Image(G4RefinedEpi,x));;
msNprimes:=List(msMarks,x->DerivedSubgroup(NormalClosure(msG,Subgroup(msG,[x]))));;
msR1:=List(msNprimes,x->CommutatorSubgroup(x,msG));;
msB:=Intersection(Concatenation([G4RefinedSeries[9]],msR1));;
if Index(msG,msB)<>2^248 then Error("subdirect quotient should have order 2^248"); fi;
msExpected:=[[111,0],[150,0],[168,0],[188,0],[221,0],[248,6],[265,17],[268,20]];;
msR:=msNprimes[1];;
for msI in [0..10] do
    msMiss:=LogInt(Index(msB,Intersection(msB,msR)),2);
    Print("level ",msI," upper log ",LogInt(Index(msG,msR),2)," remaining gap ",msMiss,"\n");
    if [LogInt(Index(msG,msR),2),msMiss]<>msExpected[msI+1] then
        Error("unexpected quotient bounds");
    fi;
    if Size(msR)=1 then break; fi;
    msR:=CommutatorSubgroup(msR,msG);
od;
