# Centralizer of the marked rank-three complement in the exact finite image.
# GAP + ANUPQ, from this directory:
# gap -q -b -T -K 768m -c 'Read("triple_centralizer.g"); ForceQuitGap(0);'
Read("pquot_refined_upper.g");;
TCM := G4Refined;;
TCMarks := List(G4RefinedMarks,g->Image(G4RefinedEpi,g));;
TCF := Subgroup(TCM,TCMarks{[1,2,3]});;
if Size(TCF)<>2^11 then Error("Expected the exact marked triple"); fi;
TCN := NormalClosure(TCM,Subgroup(TCM,[TCMarks[4]]));;
TCC := Centralizer(TCM,TCF);;
TCNC := Intersection(TCN,TCC);;
TCTop := G4RefinedSeries[6];;
TCReport := function(name,group)
    Print(name,", order 2^",LogInt(Size(group),2),
          ", elementary abelian ",IsElementaryAbelian(group),
          ", abelian ",IsAbelian(group),
          ", contained in gamma6 ",IsSubgroup(TCTop,group),"\n");
    if IsAbelian(group) then
        Print("  abelian invariants with multiplicities ",Collected(AbelianInvariants(group)),
              ", exponent ",Lcm(AbelianInvariants(group)),"\n");
    else
        Print("  nilpotency class ",NilpotencyClassOfGroup(group),
              ", Frattini quotient order 2^",
               LogInt(Size(group)/Size(FrattiniSubgroup(group)),2),"\n");
    fi;
end;;
TCReport("Centralizer of the triple",TCC);
TCReport("Intersection with the deletion kernel",TCNC);
Print("Deletion kernel order 2^",LogInt(Size(TCN),2),
      ", centralizer image under deletion order 2^",
      LogInt(Size(TCC)/Size(TCNC),2),"\n");
