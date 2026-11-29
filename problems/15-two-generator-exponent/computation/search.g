# Burnside's p^a q^b theorem eliminates orders with at most two primes.
# SmallGrp internally numbers a fixed catalog representative at each ID.
SearchOrder := function(n)
    local id, g, el, exp, i, j, h, hit, ord, fast;
    for id in IdsOfAllSmallGroups(n, IsSolvableGroup, false) do
        g := SmallGroup(id);
        el := AsSSortedList(g);
        ord := List(el, Order);
        exp := Lcm(ord);
        hit := false;
        # First try a sufficient condition using x, y and xy.
        for fast in [true,false] do
            for i in [1..Length(el)] do
                for j in [i..Length(el)] do
                    if fast and Lcm(ord[i],ord[j],Order(el[i]*el[j])) <> exp then
                        continue;
                    fi;
                    h := Subgroup(g, [el[i], el[j]]);
                    if Exponent(h) = exp then
                        if Lcm(List(Elements(h), Order)) <> exp then
                            Error("exponent mismatch");
                        fi;
                        Print(n,",",id[2],",",exp,",",i,",",j,",",Size(h),"\n");
                        hit := true;
                        break;
                    fi;
                od;
                if hit then break; fi;
            od;
            if hit then break; fi;
        od;
        if not hit then Error("counterexample at ",id); fi;
    od;
end;
Print("order,smallgrp_id,exponent,i,j,subgroup_order\n");
for n in [2..511] do
    if Length(Set(FactorsInt(n))) >= 3 then SearchOrder(n); fi;
od;
QUIT;
