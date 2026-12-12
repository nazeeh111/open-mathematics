"""Check both independent Fourier searches, all cosine intervals and the
two length-37 norm obstructions for one large individual multiplier group.
"""
from itertools import product
from math import comb, gcd, isqrt, prod
from pathlib import Path
from separation import primality, require

E=Path(__file__).resolve().parents[1]/"evidence"
B=10**6
BASES={
    "1020269":[2,[2,2,379,673]],
    "233265055386748643":[2,[2,116632527693374321]],
    "116632527693374321":[3,[2,2,2,2,5,131,68281,162989089]],
    "162989089":[11,[2,2,2,2,2,3,1697803]],
    "1697803":[3,[2,3,19,53,281]],
}
REJECT={(25,201,355,286,440):(14418802355719651,1020269),
        (107,51,342,143,360):(233265055386748643,233265055386748643)}


def chebyshev(a):
    # B^166 times 1+2 sum_{i=1}^166 cos(i theta) at cos(theta)=a/B.
    prev,cur=1,B+2*a
    for _ in range(2,167):
        prev,cur=cur,2*a*cur-B*B*prev
    return cur


def brackets(path):
    cut,*c=map(int,Path(path).read_text().split())
    require(cut==isqrt(668*B*B)+333 and 8*cut+5*B<212*B,"threshold")
    require(len(c)==333 and c[0]==B and c[1:]==c[:0:-1],"cosines")
    last=B
    for x in c[1:167]:
        require(-B<x-1<x+1<last and chebyshev(x-1)*chebyshev(x+1)<0,
                "root isolation")
        last=x-1
    return cut,c


def possibilities(v,h,r):
    d=36//h
    values=[k for k in range(d+1) if abs(v-h*(2*k-d))==1]
    require(len(values)==1,"orbit mass")
    k=values[0]
    if not r:
        return comb(d,k)
    # Number of rotations of binary words, counting each orbit once.
    fixed=0
    for shift in range(d):
        s=gcd(d,shift)
        if k*s%d==0:
            fixed+=comb(s,k*s//d)
    require(fixed%d==0,"necklaces")
    return fixed//d


def transpose_records(lines):
    rows=[]
    buffer=[]
    for line in lines:
        w=line.split()
        if w[0] in ('possible','row'):
            buffer.append(tuple(map(int,w[1:])))
        else:
            params=list(map(int,w[:6]))
            require(len(w)==12 and w[10]=='remaining' and
                    int(w[11])==len(buffer),"output record")
            yield params,int(w[7]),int(w[9]),buffer
            buffer=[];rows.append(params)
    require(not buffer and len(rows)==8,"incomplete screen")


def test_row(h,totals,masks,cut,C):
    idx={pow(2,i,37):i%9 for i in range(36)}
    require(h==4 and len(masks)==5 and all(0<=i<512 for i in masks),"survivor")
    center=[v-4*(2*t.bit_count()-9) for v,t in zip(totals,masks)]
    require(all(abs(t)==1 for t in center),"central signs")
    def sign(i):
        r,j=min(i%9,-i%9),i%37
        return center[r] if not j else (1 if masks[r]>>idx[j]&1 else -1)
    a=[sign(i) for i in range(333)]
    require(sum(a)==1 and all(a[i]==a[-i] for i in range(333)), "reflection")
    for s in range(1,167):
        require(abs(sum(a[j]*C[s*j%333] for j in range(333)))<=cut,"Fourier screen")
    x=[sum(a[i::37]) for i in range(37)]
    d=[(v-1)//2 for v in x]
    f=[167*(s==0)-sum(d[j]*d[(j+s)%37] for j in range(37)) for s in range(37)]
    # A product of the nine embeddings in the H4-fixed field.
    u=[1]+[0]*36
    for j in range(9):
        old=u
        y=[f[i*pow(2,j,37)%37] for i in range(37)]
        u=[sum(old[k]*y[r-k] for k in range(37)) for r in range(37)]
    q,p=REJECT[masks]
    require(len(set(u[1:]))==1 and u[0]-u[1]==q, "norm")
    # Independently use traces and Newton identities to recover this norm.
    power=[1]+[0]*36
    e=[1]
    traces=[]
    for j in range(1,10):
        power=[sum(power[k]*f[r-k] for k in range(37)) for r in range(37)]
        z,rem=divmod(37*power[0]-sum(power),4)
        require(rem==0,"field trace")
        traces.append(z)
        z,rem=divmod(sum((-1)**i*traces[i]*e[j-1-i] for i in range(j)),j)
        require(rem==0,"Newton identity")
        e.append(z)
    require(e[-1]==q,"second norm")
    primality(BASES)(p)
    require(q%p==0 and q%(p*p)!=0 and (p%37==36 or p*p%37==36),
            "self-conjugate obstruction")


def verify():
    cut,C=brackets(E/'cosines.txt')
    inputs=[list(map(int,s.split())) for s in (E/'symmetric9.txt').read_text().splitlines()]
    require(len(set(map(tuple,inputs)))==len(inputs)==8,"profile list")
    result=[]
    for label,which in [('symmetric',0),('symmetric-alt',1)]:
        rows=list(transpose_records((E/(label+'.txt')).read_text().splitlines()))
        require([u[0] for u in rows]==inputs,"order of profiles")
        got={}
        for (h,*v),raw,middle,late in rows:
            require(raw==prod(possibilities(t,h,j==which) for j,t in enumerate(v)),
                    "labeled search size")
            require(raw>=middle>=len(late),"stage counts")
            for w in late:
                require(w not in got, "repeated candidate")
                got[w]=(h,v)
        require(set(got)==set(REJECT),"survivor list")
        print(label,sum(z[1] for z in rows),"row choices",
              sum(z[2] for z in rows),"coarse",len(got),"fine")
        result.append(got)
    require(result[0]==result[1],"independent survivors")
    for w,(h,v) in result[0].items():
        test_row(h,v,w,cut,C)
    print("all cosine brackets verified, both surviving rows excluded by norms")


if __name__=="__main__":
    verify()
