# Check the order-32 image of the marked subgroup for the first equation.
Read("pquot_refined_upper.g");;
foMarks := List(G4RefinedMarks, x -> Image(G4RefinedEpi,x));;
foQ := Iterated(foMarks{[1,2,3,4,1,4,3]},Comm);;
foB := foMarks[2];;
foC := foMarks[3];;
foL := Group(foQ,foB,foC);;
foE := Group(foQ,foC);;
foU := Group(List(Elements(foE), e -> foB^e));;
if Size(foL)<>32 or Size(foE)<>4 or Size(foU)<>8 or not IsElementaryAbelian(foU)
   or Comm(Comm(foQ,foB),foC)<>One(foL) then
    Error("Unexpected image of the first obstruction subgroup");
fi;
Print("First obstruction subgroup in M: order 32, elementary orbit subgroup of order 8\n");
foTripleLayer := function(u,v,w)
    return Group(Iterated([u,v,w,u],Comm),Iterated([v,w,u,v],Comm),
                 Iterated([w,u,v,w],Comm));
end;;
foA := foMarks[1];;
foFreeTriple := Group(foA,foB,foC);;
foFourth := foTripleLayer(foA,foB,foC);;
if Size(foFreeTriple)<>2048 or Size(foFourth)<>8 or
   foFourth<>LowerCentralSeriesOfGroup(foFreeTriple)[4] or
   not IsElementaryAbelian(foFourth) then Error("Unexpected fourth layer"); fi;
foV := Iterated(foMarks{[1,2,3,4,1,4]},Comm);;
foTriple := Group(foV,foB,foC);;
if Size(foTriple)<>256 or NilpotencyClassOfGroup(foTriple)<>3 then
    Error("Unexpected image of the enclosing triple");
fi;
Print("Enclosing triple in M: order 256, class 3; generic central fourth layer: rank 3\n");
