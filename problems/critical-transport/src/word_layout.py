"""Geometry of the eight regions. No polymer measurements."""
from geometry import graph
N=8
sizes=(2,4,6,8)
shifts=(-1,0,1)
def bands(k):
    w=4*k-1; h=4*k
    cells={}
    for i in range(4):
        start=max(1,min(i,3-i)*k+k//4)
        for y in range(start,start+k//2):
            a,b=(k,k+k//2) if i%2==0 else (k+k//2,k)
            v=h-1-y if i>=2 else y
            for x in range(a):cells[x,v]=2*i
            for x in range(w-b,w):cells[x,v]=2*i+1
    assert set(cells.values())==set(range(N)) and all(y not in (0,h-1) for x,y in cells)
    return cells
def rows(k,mask):
    cells=bands(k);w=4*k-1
    out=[]
    for y in range(4*k):
        live=[x for x in range(w) if (x,y) not in cells or not (mask>>cells[x,y])&1]
        assert live and len(live)==live[-1]-live[0]+1
        out.append((live[0],live[-1]+1))
    return out
def request(k,j,mask):
    a=2*k-1
    return ' '.join(map(str,[4*k-1,4*k,a,a+2*j,0,0,1,0,*[n for r in rows(k,mask) for n in r]]))
def geometry(k,j,mask):
    g,a,b=graph(k,'full')
    table=bands(k)
    def ok(v):return v not in table or not ((mask>>table[v])&1)
    return {v:[w for w in nbr if ok(w)] for v,nbr in g.items() if ok(v)},a,(b[0]+2*j,b[1])
def invert(values):
    # F(S)=P(H subset S) is avoidance of the complement.
    a=list(reversed(values))
    for j in range(N):
        bit=1<<j
        for i in range(1<<N):
            if i&bit:a[i]-=a[i-bit]
    return a
def avoid(v):
    r=list(v)
    for j in range(N):
        bit=1<<j
        for i in range(1<<N):
            if i&bit:r[i]+=r[i-bit]
    return list(reversed(r))
