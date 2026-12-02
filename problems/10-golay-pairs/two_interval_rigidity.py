"""Certify a bulk sign period, then search the finitely many remaining two-interval words."""
import argparse
import json
from two_interval_signs import symbolic, templates
from two_intervals import selectors
from search4p import recover, verify

# Window width, first radius, and proposed even sign period. These integers
# are hints only; every sign equality is checked afresh by binary elimination.
HINTS = {1:(20,2,8),2:(20,5,8),3:(80,6,40),4:(160,8,72),
         5:(80,11,56),6:(320,12,248)}


def insert(pivots,row):
    while row>1:
        col=row.bit_length()-2
        if col not in pivots:
            pivots[col]=row
            return True
        row ^= pivots[col]
    return row==0


def expressions(pivots,live,columns):
    assert set(pivots)<=set(live)
    forms=[0]*columns
    free=0
    for col in range(columns):
        if col not in live:
            continue
        if col not in pivots:
            free+=1
            forms[col]=1<<free
            continue
        row=pivots[col]^(1<<(col+1))
        f=row&1
        bits=row>>1
        while bits:
            bit=bits&-bits
            j=bit.bit_length()-1
            assert j in live and j<col
            f ^= forms[j]
            bits ^= bit
        forms[col]=f
    return forms,free


def bulk(k):
    W,i,P=HINTS[k]
    width=2*(4*k+2)
    assert P%2==0 and 0<=i<i+P+1<W
    middle=templates(k,31)[3:5]
    piv={}
    for r in range(2,W-2):
        for row in middle[0 if r%2 else 1]:
            full=(row&1)|((row&~1)<<((r-2)*width))
            assert insert(piv,full)
    channels=[2*j for j in [*range(4*k-1),4*k]]+[2*j+1 for j in [*range(1,4*k),4*k+1]]
    assert len(channels)==8*k
    live={r*width+c for r in range(W) for c in channels}
    forms,_=expressions(piv,live,W*width)
    for r in (i,i+1):
        for channel in channels:
            assert forms[r*width+channel]==forms[(r+P)*width+channel]
    return W,P


def exact_signs(k,y,early_lag):
    m=4*k*y+1
    n=2*m
    s,t=selectors(m,y)
    u,v=s&~t,s&t
    width=2*(4*k+2); d=y//2; live={}
    for i in range(s.bit_length()):
        if not s>>i & 1:continue
        j,r=divmod(i,y)
        if r<=d:channel=2*j
        else:r,channel=y-r,2*(j+1)+1
        col=width*r+channel
        assert col not in live
        live[col]=i
    assert len(live)==m
    piv={}
    for radius,layer in enumerate(templates(k,y)):
        shift=(radius-2)*width
        for row in layer:
            bits=row&~1
            if shift<0:
                assert bits% (1<<(-shift+1))==0
                bits >>= -shift
            else:bits <<= shift
            if not insert(piv,bits|(row&1)):
                return 0,0,None
    forms,dim=expressions(piv,live,(d+1)*width)
    gens=[0]*(dim+1)
    for col,i in live.items():
        f=forms[col]
        while f:
            b=f&-f
            gens[b.bit_length()-1] |= 1<<i
            f ^= b
    assert dim<=20,"unexpectedly large space; no completed certificate"
    remaining={gens[0]}
    for g in gens[1:]:
        remaining.update([mask^g for mask in remaining])
    assert len(remaining)==1<<dim
    for lag in dict.fromkeys([early_lag,*range(1,s.bit_length())]):
        edges=(u&(u>>lag))|(v&(v>>lag))
        if not edges:continue
        target=edges.bit_count()
        remaining={mask for mask in remaining if 2*((mask^(mask>>lag))&edges).bit_count()==target}
        if not remaining:return dim,1<<dim,None
    mask=next(iter(remaining))
    signed=[[(-1 if mask>>i&1 else 1) if support>>i&1 else 0 for i in range(n)] for support in (u,v)]
    rows=recover(signed)
    verify(rows)
    return dim,1<<dim,rows


def run(k):
    W,P=bulk(k)
    bound=4*W+7
    result=symbolic(k,500)
    first,period=result['first_y'],result['period']
    passed=set(result['small']+result['accepted'])
    cases=[]; hits=[]
    for y in range(3,bound,2):
        representative=y if y<first else first+(y-first)%period
        if representative not in passed:continue
        dim,size,rows=exact_signs(k,y,P)
        assert size>0,"periodic parity prediction did not replay"
        cases.append([y,dim])
        if rows:hits.append({'y':y,'n':len(rows[0]),'rows':rows})
    return dict(k=k,window=W,forced_period=P,exclude_y_from=bound,
                parity=result,finite_sign_spaces=cases,
                assignments=sum(1<<dim for y,dim in cases),hits=hits)


if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('k',nargs='+',type=int,choices=sorted(HINTS))
    args=cli.parse_args()
    for k in args.k:print(json.dumps(run(k),separators=(',',':')),flush=True)
