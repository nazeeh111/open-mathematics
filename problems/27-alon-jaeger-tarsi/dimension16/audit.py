"""Independent check of the split bound on the full oriented grid. Run without -O."""
import hashlib
import json
from pathlib import Path
if not __debug__:
    raise RuntimeError("Enable assertions")
raw=Path(__file__).with_name("split-nine.json").read_bytes()
assert hashlib.sha256(raw).hexdigest()=='62f6dc0c2bb24f5d5a1690679f94be6ce9c8497d74729918490f97bea5e70008'
u,values=json.loads(raw)
assert len(u)==17 and len(values)==136
R=range(17)
K=[]
for a in R:
    p=[1]
    for i in range(16):
        y=-1 if i<a else 4
        p=[x+y*z for x,z in zip(p+[0],[0]+p)]
    K.append(p)
B=K[0]
v=[[0]*17 for _ in R]
seq=iter(values)
for i in range(1,17):
    for j in range(i,17):
        v[i][j]=v[j][i]=next(seq)*(1+(i==j))
# Coefficients on ordered cells, doubled to clear halves in the objective.
D=10**30
total=2*sum(x*y for x,y in zip(u,B))
for a in R:
    for b in R:
        w=sum(K[a][i]*K[b][j]*v[i][j] for i in R for j in R)-u[a]-u[b]
        z=D*(a+b==5)-5**16*v[a][b]
        if a*b==0:
            if a==b: total+=w+z
            continue
        lim=min(B[a],B[b])
        if a+b>=9 and a+b<32: total+=min(0,w)*lim
        if a+b>=5: total+=min(0,z)*lim
assert total==2*119326425090749302459555596771328
print(total//2, 'circuits at least', (total+4*D-1)//(4*D))
