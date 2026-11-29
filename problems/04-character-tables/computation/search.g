# Run from any directory with: gap -q -b --nointeract --quitonbreak /path/to/search.g
# Set SearchOrders before Read(...) to select different SmallGroups orders.
if not IsBound(SearchOrders) then
    SearchOrders := Filtered([1..383], n -> Length(Set(FactorsInt(n))) > 1);
fi;

OrdinaryValues := group -> List(Irr(CharacterTable(group)), row -> List(row));;

OrdinaryTableMatch := function(left, right)
    local correspondence, transformed;
    correspondence := TransformingPermutations(left, right);
    if correspondence <> fail then
        transformed := Permuted(List(left, row -> Permuted(row, correspondence.columns)),
                                correspondence.rows);
        if transformed <> right then
            Error("row and column certificate does not reproduce the second table");
        fi;
    fi;
    return correspondence;
end;;

# These tables match as matrices even though the groups have different element orders.
if OrdinaryTableMatch(OrdinaryValues(DihedralGroup(8)),
                      OrdinaryValues(QuaternionGroup(8))) = fail then
    Error("ordinary character table positive control failed");
fi;
if OrdinaryTableMatch(OrdinaryValues(SymmetricGroup(4)),
                      OrdinaryValues(SL(2, 3))) <> fail then
    Error("ordinary character table negative control failed");
fi;

ClassProfile := function(group, derived)
    local profile, class;
    profile := [[], []];
    for class in ConjugacyClasses(group) do
        if Representative(class) in derived then
            Add(profile[1], Size(class));
        else
            Add(profile[2], Size(class));
        fi;
    od;
    Sort(profile[1]);
    Sort(profile[2]);
    return profile;
end;;

SearchOrder := function(order)
    local groups, count, group, derived, witness, witnesses, abelianDerived,
          profile, values, match, pairs, hits;
    if not SmallGroupsAvailable(order) then
        Error("SmallGroups data unavailable for order ", order);
    fi;
    groups := AllSmallGroups(order);
    count := Length(groups);
    if count <> NumberSmallGroups(order) then
        Error("catalog count mismatch at order ", order);
    fi;
    witnesses := [];
    for group in groups do
        if IsSolvableGroup(group) and DerivedLength(group) = 4 then
            derived := DerivedSubgroup(group);
            Add(witnesses, rec(group := group, derivedSize := Size(derived),
                profile := ClassProfile(group, derived), values := fail));
        fi;
    od;

    abelianDerived := 0;
    pairs := 0;
    hits := 0;
    if not IsEmpty(witnesses) then
        for group in groups do
            derived := DerivedSubgroup(group);
            if not IsTrivial(derived) and IsAbelian(derived) then
                abelianDerived := abelianDerived + 1;
                if ForAny(witnesses, item -> item.derivedSize = Size(derived)) then
                    profile := ClassProfile(group, derived);
                    values := fail;
                    for witness in witnesses do
                        if witness.derivedSize = Size(derived) and witness.profile = profile then
                            pairs := pairs + 1;
                            if values = fail then
                                values := OrdinaryValues(group);
                            fi;
                            if witness.values = fail then
                                witness.values := OrdinaryValues(witness.group);
                            fi;
                            match := OrdinaryTableMatch(values, witness.values);
                            if match <> fail then
                                hits := hits + 1;
                                Print("# matching IDs: ", IdGroup(group), " ",
                                      IdGroup(witness.group), " rows=", match.rows,
                                      " columns=", match.columns, "\n");
                            fi;
                        fi;
                    od;
                fi;
            fi;
        od;
    fi;
    Print(order, ",", count, ",", Length(witnesses), ",", abelianDerived,
          ",", pairs, ",", hits, "\n");
end;;

Print("# GAP ", GAPInfo.Version, "; SmallGrp ", PackageInfo("smallgrp")[1].Version, "\n");
Print("order,groups,length_4,length_2_if_length_4_exists,matrix_comparisons,matches\n");
for SearchOrderValue in SearchOrders do
    SearchOrder(SearchOrderValue);
od;
Print("# completed ", Length(SearchOrders), " orders\n");
