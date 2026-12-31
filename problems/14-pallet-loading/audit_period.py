"""Independent check of the seven-column eventual comparisons.
For the interior copy choose arbitrary counts of additional copies before
and after the current one. For its neighbors use the corresponding offsets.
The constant and both slopes test every order and equality used by the lift.
"""
from itertools import combinations
from collections import Counter
from signed_strip import seven_height,seven_row,seven_tags
if not __debug__:raise RuntimeError('Please enable assertions')
stats=Counter()

def primitives(t,j):
    length=2*seven_height(t)+1
    xs=[-1,0,1,-t,1-t];ys=[-1,0,1,t-1,t];types=[]
    def record(k):
        row=seven_row(t,k)
        types.append(tuple((i,c) for i,c,x,y in row))
        for i,c,x,y in row:
            h=int(c in 'TB');v=int(c in 'UB')
            xs.extend([x,x+h,x+1-h])
            ys.extend([y,y+v-1,y-v])
    for z in (j-1,j):
        if 0<=z<length:record(z)
    for z in (j,j+1):
        if z>length:continue
        if z>=2:
            k=min((t-6)//12,(z-2)//4)
            d=12*k
            r=d if k else 2
            xs.extend([0,-d-3,-r,1-r])
            for l in range(2+4*k,z):record(l)
        ends=seven_tags(t,z)
        types.append(tuple(j0 for j0,x in ends))
        xs.extend(x for j0,x in ends)
    return types,xs,ys

def check(t,j,a,b):
    def at(x,y):return primitives(t+12*(x+y),j+a*x+b*y)
    base=at(0,0);plus=at(1,0);next_=at(0,1)
    assert base[0]==plus[0]==next_[0]
    for r in (1,2):
        A=base[r]
        B=[i-v for i,v in zip(plus[r],A,strict=True)]
        C=[i-v for i,v in zip(next_[r],A,strict=True)]
        for u,v in zip(B,C,strict=True):
            assert not u%2 and not v%2
            stats['parities']+=1
        for i,j0 in combinations(range(len(A)),2):
            w=A[i]-A[j0]
            x=B[i]-B[j0]
            y=C[i]-C[j0]
            assert (not w and not x and not y) or (w and w*x>=0 and w*y>=0)
            stats['orders']+=1
        for i,j0 in [(2,1),(1,2),(2**80+1,2**130)]:
            actual=at(i,j0)
            assert actual[0]==base[0]
            assert actual[r]==[c+i*u+j0*v for c,u,v in zip(A,B,C)]
    stats['families']+=1

for base in range(6,17,2):
    t=base+48
    Y=2*seven_height(t)+1
    for j in range(6):check(t,j,0,0)
    for j in range(6,18):
        # 4 copies present. Vary additional copies on each side.
        # The final transition into the ending keeps the ending anchored.
        if j>=14:check(t,j,4,4)
        else:check(t,j,4,0)
    for j in range(18,Y+1):check(t,j,4,4)
print('PASS',stats)
