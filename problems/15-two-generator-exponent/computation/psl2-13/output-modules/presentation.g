# Verify the exact seven-relator presentation used by compute.py.
SizeScreen([120,24]);;
f:=FreeGroup("u","l");; g:=GeneratorsOfGroup(f);;
words:=[[-1,2,-1,-1,2,-1],[1,-2,1,-2,1,-2],[2,1,2,1,2,2,2,1,2,1,2,2],
[2,2,2,2,2,2,2,2,2,2,2,2,2],[2,2,2,-1,-1,-2,-1,-1,-1,-2,-1,-1,2,2],
[-1,-1,-2,-2,-2,-2,-1,-2,-2,-2,-2,-1,-1,-2,-2],
[-2,-1,-2,-2,-1,-2,-2,-1,-2,-2,-1,-2,-2,-1,-2,-2,-1,-2]];;
rels:=List(words,w->Product(List(w,i->g[AbsInt(i)]^SignInt(i))));;
p:=f/rels;;
k:=GF(13);; u:=[[1,1],[0,1]]*One(k);; l:=[[1,0],[1,1]]*One(k);;
sl:=Group(u,l);; orb:=Orbit(sl,[1,0]*One(k),OnLines);;
a:=ActionHomomorphism(sl,orb,OnLines);; s:=Image(a);;
hom:=GroupHomomorphismByImages(p,s,GeneratorsOfGroup(p),[Image(a,u),Image(a,l)]);;
if hom=fail or Size(Image(hom))<>1092 or Size(p)<>1092 then Error("presentation mismatch"); fi;
Print("Presentation order 1092; prescribed transvections give an isomorphism.\n");
QUIT;
