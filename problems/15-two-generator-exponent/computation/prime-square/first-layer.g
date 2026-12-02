# Dimension of the regular module modulo the span of unipotent coset sums.
CheckExponentLayer := function(p)
  local s, t, sylows, elements, rows, h, c, line, v, rank, dimension;
  s := PSL(2,p);
  t := SylowSubgroup(s,p);
  sylows := AsList(ConjugacyClassSubgroups(s,t));
  elements := AsSSortedList(s);
  rows := [];
  for h in sylows do
    for c in RightCosets(s,h) do
      v := ListWithIdenticalEntries(Length(elements),Zero(GF(p)));
      for line in AsList(c) do v[PositionSorted(elements,line)] := One(GF(p)); od;
      ConvertToVectorRep(v,p);
      Add(rows,v);
    od;
  od;
  rank := RankMat(rows);
  dimension := Size(s)-rank;
  if dimension<>(p-1)^3/4 then Error("unexpected first layer"); fi;
  Print(p," ",Size(s)," ",Length(rows)," ",rank," ",dimension,"\n");
end;;
for prime in [5,7,11,13,17] do CheckExponentLayer(prime); od;
QUIT;
