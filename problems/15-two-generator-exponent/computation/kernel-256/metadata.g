# Characteristic sections of every identifier retained in enumerate.txt.
LoadPackage("smallgrp");;
SizeScreen([200,24]);;
ids := [10297,55627,55628,55638,55641,55642,55682,55984,55985,55991,55992,
        56060,56064,56065,56066,56067,56083,56084,56085,56087,56088,56089,56090,56091];;

Metadata := function(ids)
  local id,k,z,der,omega,t,lines,l;
  Print("id,exponent,center,center-two-rank,derived,intersection-with-center-two-torsion,",
        "central quotient,frattini-is-center,involution-generated-order\n");
  for id in ids do
    k := SmallGroup(256,id);
    z := Centre(k);
    der := DerivedSubgroup(k);
    omega := Filtered(AsList(z),w->Order(w)<=2);
    t := k/z;
    lines := Size(Intersection(der,Group(omega)));
    l := Group(Filtered(AsList(k),w->Order(w)<=2));
    Print(id,",",Exponent(k),",",AbelianInvariants(z),",",LogInt(Length(omega),2),",",
          AbelianInvariants(der),",",lines,",",StructureDescription(t),",",
          FrattiniSubgroup(k)=z,",",Size(l),"\n");
    if id=56060 then
      Print("56060 structure: ",StructureDescription(k),", involution-generated subgroup center ",
            AbelianInvariants(Centre(l)),", derived ",AbelianInvariants(DerivedSubgroup(l)),
            ", elementary ",IsElementaryAbelian(l),", quotient ",StructureDescription(k/l),
            ", derived in involution-generated subgroup ",IsSubgroup(l,der),
            ", center involutions contained ",IsSubset(l,omega),
            ", center fourth-power order ",Size(Group(List(AsList(z),w->w^4))),"\n");
    elif id=56085 then
      Print("56085 derived equals Frattini ",der=FrattiniSubgroup(k),
            ", derived equals center squares ",der=Group(List(AsList(z),w->w^2)),
            ", quotient by center involutions ",StructureDescription(k/Group(omega)),"\n");
    fi;
  od;
end;;
Metadata(ids);
QUIT;
