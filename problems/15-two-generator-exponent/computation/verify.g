# Check each saved pair directly, and compare the list of covered IDs.
rows := SplitString(Chomp(StringFile("witnesses.csv")), "\n");;
covered := [];;
for row in rows{[2..Length(rows)]} do
    a := List(SplitString(row, ","), Int);
    id := a{[1,2]};
    g := SmallGroup(id);
    el := AsSSortedList(g);
    h := Group(el[a[4]],el[a[5]]);
    if Lcm(List(el,Order)) <> a[3] or Lcm(List(Elements(h),Order)) <> a[3]
       or Size(h) <> a[6] or IsSolvableGroup(g) then
        Error("invalid certificate at ", id);
    fi;
    Add(covered,id);
od;
expected := [];;
for n in [2..511] do
    if Length(Set(FactorsInt(n))) >= 3 then
        Append(expected,IdsOfAllSmallGroups(n,IsSolvableGroup,false));
    fi;
od;
if covered <> expected then Error("catalog coverage mismatch"); fi;
Print("Verified ",Length(covered)," pairs and catalog coverage.\n");
QUIT;
