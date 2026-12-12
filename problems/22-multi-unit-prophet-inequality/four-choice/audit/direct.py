"""Finite policy integrated directly with outward rounding. No ODE or asymptotic expansion."""
from math import comb
from pathlib import Path
from fractions import Fraction as F
from hashlib import sha256

S=1<<160
D=10**7*360
mesh=4000
assert D%mesh==0
r=list(map(int,Path("../rates.txt").read_text().split()))
assert len(r)==1440 and min(r)>5000 and max(r)<220000000
def coverage(n):
    # One state probability for each positive slot count. Index 0 absorbs exhaustion.
    den=n*D
    pieces=[]
    mass=[0,0,0,0,S]
    for i in range(n,0,-1):
        lo=360*(i-1)
        hi=360*i
        a=lo//n
        b=(hi-1)//n
        assert b-a<=1
        new=[0]*5
        for j in range(1,5):
            offset=(j-1)*360
            split=min(hi,(a+1)*n)
            q=(split-lo)*r[offset+a]+(hi-split)*r[offset+b]
            assert D//2000<q<22*D
            pieces.append((q,mass[j]))
            new[j-1]+=mass[j]*q//den
            new[j]+=mass[j]*(den-q)//den
        mass=new
    pieces.sort()
    total=sum(w for q,w in pieces)
    # For 0 <= x <= 1/2000, the coverage is x times total/(n*S) and the prophet is at most x.
    assert total*100000>=n*S*89454
    bound=total*10**9//(n*S)
    arg=0
    pos=left=0
    def count(u):
        nonlocal pos,left,total
        X=u*(D//mesh)
        while pos<len(pieces) and pieces[pos][0]<=X:
            q,w=pieces[pos]
            left+=q*w
            total-=w
            pos+=1
        return left+total*X
    # Upper tangent to E min(4,Bin(n,x/n)), differentiated as a function of x.
    e=n-4
    bits=bin(e)[2:]
    d=n*mesh
    d4=d**4
    weights=[(4-j)*comb(n,j) for j in range(4)]
    slopes=[comb(n-1,j) for j in range(4)]
    for u in range(3,mesh*22,2):
        a=d-u
        power=S
        for k in bits:
            power=power*power//S
            if k=="1":power=power*a//d
        X=[a**3,u*a*a,u*u*a,u**3]
        gap=a*sum(c*v for c,v in zip(weights,X))
        change=n*sum(c*v for c,v in zip(slopes,X))
        assert gap>change
        for side in (-1,1):
            upper=4*S-power*(gap-side*change)//d4
            value=count(u+side)
            assert value*100000 >= 89454*upper*den
            rb=value*10**9//(upper*den)
            if rb<bound: bound,arg=rb,u+side
    # Beyond 22 use monotonicity and a four-unit cap.
    cap=count(22*mesh)
    assert total==0 and cap*100000>=89454*4*S*den
    print(n,'lower ratio in billionths',min(bound,cap*10**9//(4*S*den)),'tightest mesh endpoint',arg/mesh,'through x=22',flush=True)

data=Path('../bounds.txt').read_bytes()
rows=[tuple(map(int,line.split())) for line in data.splitlines()]
assert [n for n,l,u in rows]==list(range(5,1801))
Z=2**61
prev=Z
diff=[]
for n,l,u in rows:
    assert 0<l<=u<Z and 200*n*n*(prev-u)>=Z
    diff.append((prev-u,n))
    prev=l
print('sha',sha256(data).hexdigest(),'gaps',len(diff),'minimum raw',min(diff),'minimum scaled', min((n*n*d,n) for d,n in diff),flush=True)
mg=60*F('0.89454')*F('1.117875')-F('59.984012')-F('11.32')/1800-F('0.0002')
assert mg>F('.008') and F('.187')*F('.89')>(100+200*F('.89454'))/1800
print('mg',mg,'ratio to target',200*mg,flush=True)
for n in [1800,1801,1802,1823,1979,1981,2159,3601,10139]:
    coverage(n)
