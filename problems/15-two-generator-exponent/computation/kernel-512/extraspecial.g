# Color the commuting-involution graph of each orthogonal Sylow subgroup.
IndependentColoring := function(involutions)
  local n, graph, degrees, order, colors, vertex, color, placed, i, j;
  n := Length(involutions);
  graph := List([1..n],i->BlistList([1..n],[]));
  for i in [1..n] do
    for j in [1..i-1] do
      if involutions[i]*involutions[j]=involutions[j]*involutions[i] then
        graph[i][j] := true;
        graph[j][i] := true;
      fi;
    od;
  od;
  degrees := List(graph,SizeBlist);
  order := [1..n];
  SortParallel(List(degrees,x->-x),order);
  colors := [];
  for vertex in order do
    placed := false;
    for color in colors do
      if ForAll(color,x->not graph[vertex][x]) then
        Add(color,vertex);
        placed := true;
        break;
      fi;
    od;
    if not placed then Add(colors,[vertex]); fi;
  od;
  if not ForAll(colors,c->ForAll(c,i->ForAll(c,j->not graph[i][j]))) then
    Error("not a coloring");
  fi;
  return Length(colors);
end;;

for sign in [1,-1] do
  p := SylowSubgroup(GO(sign,8,2),2);
  involutions := Filtered(AsList(p),x->Order(x)=2);
  colors := IndependentColoring(involutions);
  Print(sign,", Sylow order ",Size(p),", involutions ",Length(involutions),
        ", colors ",colors,"\n");
  if colors>=255 then Error("coloring does not rule out rank eight"); fi;
od;
QUIT;
