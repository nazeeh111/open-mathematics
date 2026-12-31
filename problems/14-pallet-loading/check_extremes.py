"""Small additional check on the sample arrays of the signed construction."""
from diagonal_template import cases,samples
checked=occupied=0
for c in cases():
    if c[3]!=0:
        continue
    for A in samples(*c).values():
        X=max(i for i,j in A)
        Y=max(j for i,j in A)
        for (i,j),(M,h,v,g,f,K,L,x,y,t) in A.items():
            if not M:
                continue
            assert i==0 or K>0
            assert j==0 or L>0
            assert i==X-1 or K<t
            assert j==Y-1 or L<t
            occupied+=1
        checked+=1
print(checked,occupied)
