CheckExponentMateSubgroup := function(p)
  local S, target, H;
  S := PSL(2,p);;
  target := Exponent(S);;
  while target mod p = 0 do target := target/p; od;
  H := First(MaximalSubgroupClassReps(S),T -> Size(T) mod p <> 0 and Exponent(T) = target);;
  if H=fail then Error("missing subgroup"); fi;
  if MinimalGeneratingSet(H)=fail or Length(MinimalGeneratingSet(H))>2 then Error("generator bound"); fi;
  Print(p," ",StructureDescription(H)," ",Size(H)," ",target,"\n");
end;;
for prime in [5,7,11] do CheckExponentMateSubgroup(prime); od;
QUIT;
