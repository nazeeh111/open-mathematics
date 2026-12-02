# Replay the unmodified Stationary constructor without starting other lists.
source := StringFile("enumerate.g");;
stop := PositionSublist(source,"stationary := Stationary();;");;
if stop=fail then Error("stationary construction boundary missing"); fi;
Read(InputTextString(source{[1..stop-1]}));;
counts := List([1..3],i->[0,0]);;
for entry in Stationary() do
  k := entry[1];;
  tag := entry[2];;
  msize := tag[2][1];;
  row := Position([16,32,64],msize);;
  counts[row][1] := counts[row][1]+1;;
  z := Centre(k);;
  if msize=16 then z := Intersection(z,FrattiniSubgroup(k)); fi;
  if Number(AsList(z),x->Order(x)=2)>=3 then
    counts[row][2] := counts[row][2]+1;
  fi;
od;
Print("factor order, presentations, central-line exclusions\n");;
for i in [1..3] do Print([16,32,64][i]," ",counts[i][1]," ",counts[i][2],"\n"); od;
QUIT;
