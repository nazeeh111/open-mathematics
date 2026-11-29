# Necessary automorphism test for a smallest witness of order 32768.
# Run with: gap -q -b --nointeract --quitonbreak boundary-aut.g
# Write D = H'', N = H', J = image(H -> Aut(D)), K = J', and I = Inn(D).
# Then K' = I, |K:I| divides 16, and |J:K| divides 32.
SizeScreen([120, 24]);;

BoundaryAutomorphismImages := function(group, sylow, inner)
    local center, elements, nontrivialCommutator, centralRows, actionPermutation,
          isomorphism, pcSylow, pcInner, pcAction, actionGenerators, action,
          centerClass, centerImage, centerOrbits, cover, derivedCover, quotientMap,
          candidateClass, candidate, normalizer, normalizerAction, normalizerMap,
          extensionClass, extension, extensionLift, imageTests, kernelTests, extensionTests;
    center := Center(group);
    if Length(AbelianInvariants(center)) < 3 then
        Error("center-rank requirement for the orbit-of-four argument failed");
    fi;
    # With |D:Z(D)| = 4 there is a unique nonlinear character of D above
    # each central character that takes the value -1 on D'.
    elements := List(ConjugacyClasses(center), Representative);
    nontrivialCommutator := First(AsList(DerivedSubgroup(group)), x -> not IsOne(x));
    centralRows := Filtered(List(Irr(center), row -> List(row)),
                            row -> row[Position(elements, nontrivialCommutator)] = -1);
    if Length(centralRows) <> 8 then
        Error("unexpected number of central characters above the commutator");
    fi;
    actionPermutation := function(automorphism)
        local permutation;
        permutation := PermList(List(elements, x -> Position(elements, Image(automorphism, x))));
        return PermList(List(centralRows, row -> Position(centralRows, Permuted(row, permutation))));
    end;

    isomorphism := IsomorphismPcGroup(sylow);
    pcSylow := Image(isomorphism);
    pcInner := Image(isomorphism, inner);
    actionGenerators := List(GeneratorsOfGroup(pcSylow),
        g -> actionPermutation(PreImagesRepresentative(isomorphism, g)));
    action := Group(actionGenerators);
    pcAction := GroupHomomorphismByImages(pcSylow, action, GeneratorsOfGroup(pcSylow), actionGenerators);
    if pcAction = fail or not IsSubgroup(Kernel(pcAction), pcInner) then
        Error("central-character action does not define a homomorphism");
    fi;

    imageTests := 0;
    kernelTests := 0;
    extensionTests := 0;
    for centerClass in ConjugacyClassesSubgroups(action) do
        # J must induce a nonabelian group of order eight on the center.
        # Each orbit on the chosen central characters has size four and
        # trivial common kernel. Conjugacy preserves both conditions.
        centerImage := Representative(centerClass);
        if Size(centerImage) = 8 and not IsAbelian(centerImage) then
            centerOrbits := OrbitsDomain(centerImage, [1..Length(centralRows)], OnPoints);
            if ForAll(centerOrbits, orbit -> Length(orbit) = 4 and ForAll([1..Length(elements)],
                column -> IsOne(elements[column]) or
                    ForAny(orbit, row -> centralRows[row][column] <> 1))) then
                imageTests := imageTests + 1;
                cover := PreImage(pcAction, centerImage);
                # J lies in cover, so K lies in cover' and I lies in cover''.
                derivedCover := DerivedSubgroup(cover);
                if IsSubgroup(DerivedSubgroup(derivedCover), pcInner) then
                    quotientMap := NaturalHomomorphismByNormalSubgroup(derivedCover, pcInner);
                    for candidateClass in ConjugacyClassesSubgroups(Image(quotientMap)) do
                        if 16 mod Size(Representative(candidateClass)) = 0 then
                            candidate := PreImage(quotientMap, Representative(candidateClass));
                            if Size(Image(pcAction, candidate)) = 2 and DerivedSubgroup(candidate) = pcInner then
                                kernelTests := kernelTests + 1;
                                # J normalizes K and corresponds to a subgroup
                                # of the normalizer modulo K.
                                normalizer := Normalizer(cover, candidate);
                                normalizerAction := Image(pcAction, normalizer);
                                if normalizerAction = centerImage then
                                    normalizerMap := NaturalHomomorphismByNormalSubgroup(normalizer, candidate);
                                    for extensionClass in ConjugacyClassesSubgroups(Image(normalizerMap)) do
                                        extension := Representative(extensionClass);
                                        if Size(extension) >= 4 and 32 mod Size(extension) = 0
                                            and IsAbelian(extension) then
                                            extensionLift := PreImage(normalizerMap, extension);
                                            if Image(pcAction, extensionLift) = centerImage then
                                                extensionTests := extensionTests + 1;
                                                if DerivedSubgroup(extensionLift) = candidate then
                                                    Print(IdGroup(group), " viable after ", imageTests,
                                                        " central-image classes, ", kernelTests, " K classes, ",
                                                        extensionTests, " extension classes",
                                                        "; J size ", Size(extensionLift),
                                                        "; J' size ", Size(candidate), "\n");
                                                    return true;
                                                fi;
                                            fi;
                                        fi;
                                    od;
                                fi;
                            fi;
                        fi;
                    od;
                fi;
            fi;
        fi;
    od;
    Print(IdGroup(group), " ruled out after ", imageTests, " central-image classes, ",
        kernelTests, " K classes, ", extensionTests, " extension classes\n");
    return false;
end;;

RunBoundaryAutomorphismTest := function()
    local index, group, sylow, inner, candidates, initialSurvivors, survivors;
    candidates := 0;
    initialSurvivors := [];
    survivors := [];
    for index in [1..NrSmallGroups(64)] do
        group := SmallGroup(64, index);
        if Size(DerivedSubgroup(group)) = 2 and Index(group, Center(group)) = 4 then
            candidates := candidates + 1;
            sylow := SylowSubgroup(AutomorphismGroup(group), 2);
            inner := Group(List(GeneratorsOfGroup(group), x -> InnerAutomorphism(group, x)));
            if IsSubgroup(DerivedSubgroup(DerivedSubgroup(sylow)), inner) then
                Add(initialSurvivors, index);
                if BoundaryAutomorphismImages(group, sylow, inner) then
                    Add(survivors, index);
                fi;
            fi;
        fi;
    od;
    Print("candidate IDs tested: ", candidates, "; preliminary survivors: ", initialSurvivors,
        "; refined survivors: ", survivors, "\n");
end;;

RunBoundaryAutomorphismTest();
