Read("pquot_refined_upper.g");;
srMarks := List(G4RefinedMarks, x -> Image(G4RefinedEpi,x));;
srWords := List(Arrangements([2,3,4],3), p -> [1,p[1],p[2],p[3],1,p[3]]);;
srImage := Group(List(srWords, w -> Iterated(srMarks{w},Comm)));;
if not IsElementaryAbelian(srImage) or Size(srImage) <> 64 then
    Error("Unexpected six-root subgroup in the maximal finite image");
fi;
Print("Six-root image has binary dimension six.\n");
