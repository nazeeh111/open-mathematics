"""Coordinates shared by the independent walk, magnet and chord calculations."""
from math import sqrt
CASES=('full','L','B','P','S','U')
def layout(k,case):
    W,H=4*k-1,4*k
    a=(W//2,0); b=(W//2,H-1)
    def limits(y):
        mid=k<=y<3*k
        return {'full':(0,W),'L':(k*mid,W),'B':(2*k*mid,W),
                'P':(k*(y<2*k),W),'Q':(0,W-k*(y>=2*k)),
                'S':(k*(y<2*k),W-k*(y>=2*k)),'U':(k*mid,W-k*mid)}[case]
    return W,H,a,b,[limits(y) for y in range(H)]

def graph(k,case):
    W,H,a,b,rows=layout(k,case)
    vs={(x,y) for y,(l,r) in enumerate(rows) for x in range(l,r)}
    adj={v:[] for v in sorted(vs,key=lambda v:v[::-1])}
    for (x,y),neigh in adj.items():
        for u in ((x+1,y),(x-1,y),(x,y+1-2*((x+y)%2))):
            if u in vs: neigh.append(u)
    return adj,a,b

def contract_input(k,case,n,weight=0,source=1,mode=0):
    W,H,a,b,rows=layout(k,case)
    return ' '.join(map(str,(W,H,a[0],b[0],n,weight,source,mode,*[t for row in rows for t in row])))
