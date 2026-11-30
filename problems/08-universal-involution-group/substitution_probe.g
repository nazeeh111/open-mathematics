Read("pquot_refined_upper.g");;
spM:=List(G4RefinedMarks,x->Image(G4RefinedEpi,x));;
spRel:=ShallowCopy(G4Rel);;
for spPerm in Arrangements(G4Marks,4) do
    spThree:=[spPerm[1],spPerm[2],spPerm[3]^spPerm[4]];
    Add(spRel,(Product(spThree{G4RefinedLift})*spPerm[4])^4);
od;
# Recover the shortest repeating prefix; for this presentation each
# equation is an involution square or a fourth power. Reduce signs
# only after detecting the power since all substituted marks square to one.
spPatterns:=function(word)
  local w,i,n;
  w:=List(LetterRepAssocWord(word),AbsInt);
  for n in [4,2] do
    if Length(w) mod n=0 then
      i:=Length(w)/n;
      if Concatenation(List([1..n],j->w{[1..i]}))=w then return [w{[1..i]},n]; fi;
    fi;
  od;
  return [w,1];
end;;
spPool:=List(spRel,spPatterns);;
spCheck:=function(m,label)
 local nodes,p,j,r,idx,vals,count,normal;
 nodes:=[[]]; vals:=[One(G4Refined)]; count:=0; normal:=[];
 for p in spPool do
    idx:=1;
    for j in p[1] do
       if not IsBound(nodes[idx][j]) then
           Add(vals,vals[idx]*m[j]);
           nodes[idx][j]:=Length(vals); Add(nodes,[]);
       fi;
       idx:=nodes[idx][j];
    od;
    r:=vals[idx]^p[2];
    if r<>vals[1] then
       if count=0 then Print("first defect ",label,": ",p,"\n"); fi;
       count:=count+1; AddSet(normal,r);
    fi;
 od;
 Print(label,": ",Length(spPool)," equations; failures ",count,", distinct ",Length(normal),"\n");
 return normal;
end;;
spDefects:=[];
for spWord in [[2,1,2],[3,1,3],[1,2,3,1,3,2,1],
    [1,2,1,2,3,2,3,1,3,2,3],[1,2,3,1,2,3,1,2,3,2,3]] do
 spArg:=Product(spM{spWord});
 UniteSet(spDefects,spCheck([spArg,spM[2],spM[3],spM[4]],spWord));
od;
if Length(spPool)<>31752 or not IsEmpty(spDefects) then Error("Failed marking-map check"); fi;
for spPerm in [[2,1,3,4],[2,3,4,1]] do
    if not IsEmpty(spCheck(spM{spPerm},spPerm)) then Error("Failed permutation check"); fi;
od;
