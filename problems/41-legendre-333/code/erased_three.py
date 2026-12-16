"""Local linear consistency tests for the ten exceptional margins."""
import json,itertools
from collections import defaultdict
from hashlib import sha256
import three_partner as tp
from four import entries
from lift import project
import shifted_lifts

if not __debug__:
    raise SystemExit('Disable Python optimization.')

BOOK='250b5ba33e62c8799aba63af5ce8671c2721de012dfc2890565c7da96cc9e020'
pows=[pow(2,i,37) for i in range(12)]
H=[1,10,26]


def options(v):
    return {(a-c,b-c):(a,b,c)for a,b,c in itertools.product((-3,-1,1,3),repeat=3)if a+b+c==v}


def reduce3(columns):
    d=len(columns[0]);n=len(columns)
    basis=[];idx=[]
    for i,col in enumerate(columns):
        z=col[:]+[int(i==j)for j in range(n)]
        for k,u in zip(idx,basis):z=[(a-z[k]*b)%3 for a,b in zip(z,u)]
        k=next((j for j in range(d)if z[j]%3),None)
        if k!=None:
            idx.append(k);basis.append([a*z[k]%3 for a in z])
    def reduce(y):
        z=y+[0]*n
        for k,u in zip(idx,basis):z=[(a-z[k]*b)%3 for a,b in zip(z,u)]
        return z
    return idx,basis,reduce
def patterns(y):
    for i,t in enumerate(pows+[0]):
        loc=[(t*h)%37 for h in (H if t else [1])]
        a=[list(options(y[j]).values())for j in loc]
        pats=defaultdict(set)
        for cols in itertools.product(*a):
            d=tuple(tuple(b-a for a,b in zip(cols[j],cols[(j+1)%len(loc)]))for j in range(len(loc)))
            if any(u%6 for v in d for u in v):continue
            D=tuple(tuple(u//6 for u in v)for v in d)
            pats[D].add(cols[0])
        assert pats
        yield i,loc,pats
def setup(s):
    y=entries(s)
    m=[[a%3,0,0] for a in y]
    delta=[[(y[10*i%37]-v)//6,0,0] for i,v in enumerate(y)]
    zero=[0,0,0]
    def L(v,u):
        def b(a,c):
            return a[0]*(c[1]-c[2])+a[1]*(c[2]-c[0])+a[2]*(c[0]-c[1])
        return [sum(b(v[j],u[(j+d)%37])+b(u[j],v[(j+d)%37])for j in range(37))%3 for d in range(1,19)]
    ls=list(patterns(y))
    cols=[L([[0,1,-1]if j in loc else zero for j in range(37)],delta)for i,loc,p in ls]
    idx,base,red=reduce3(cols)
    forms=[];data=[]
    for i,loc,p in ls:
        if i==12:continue
        w=[]
        for d,triples in sorted(p.items()):
            v=[zero]*37
            for j,z in zip(loc,d):v[j]=z
            r=red(L(m,v))
            forms.append(r[:18])
            a=min(sum(abs(b)==3 for b in t)for t in triples)
            w.append((a,d,sorted(triples),r[:18]))
        data.append(w)
    rows=list(map(list,zip(*forms)))
    picks=[]
    for i,row in enumerate(rows):
        if len(reduce3([rows[k]for k in [*picks,i]])[0])>len(picks):picks.append(i)
    return len(idx),picks,[[[a,d,t,sum(r[j]*3**k for k,j in enumerate(picks))]for a,d,t,r in w]for w in data]



def sources(s,lim):
    rank,rows,data=setup(s)
    header=[lim,len(rows),*entries(s)]
    t=list(options(entries(s)[0]).values())
    data.append([[min(sum(abs(b)==3 for b in x)for x in t),[[0]*3]*3,t,0]])
    lines=[' '.join(map(str,header))]
    for w in data:
        lines.append(str(len(w)))
        for a,d,z,key in w:
            b=[a,key,*[v for row in d for v in row],len(z),*[b for v in z for b in v]]
            lines.append(' '.join(map(str,b)))
    return (('\n'.join(lines)+'\n').encode(),
            (' '.join(map(str,[lim,*entries(s)]))+'\n').encode(),rank,len(rows))


def cases(exceptions):
    lim={}
    for x,r,h,y in exceptions:
        values=entries(x)
        cost=3*sum(max(0,(abs(a)-3)//2)for a in values[:12])+max(0,(abs(values[12])-3)//2)
        lim[y]=max(lim.get(y,0),55-cost)
    assert len(lim)==6
    return [(s,lim[s])for s in sorted(lim)]


def positive():
    # B_0=-3 except B_0(1)=3, B_1=B_2=-1. C_B is invariant by
    # translation to j=1, and the change pattern at j=1 is nonzero.
    w=[(-3 if i%37!=1 else 3)if i%3==0 else -1 for i in range(111)]
    q=tp.corr(w)
    assert all(q[i*10%111]==q[i] and (w[i*10%111]-w[i])%3==0 for i in range(111))
    assert any(w[i*10%111]!=w[i] for i in range(111))
    return ''.join(str((i+9)//2)for i in project(w,37)),37


def read():
    data=(tp.E/'erased-three.json').read_bytes()
    assert sha256(data).hexdigest()==BOOK
    return json.loads(data)


def verify(exceptions=None):
    if exceptions is None:exceptions=list(tp.exceptions(tp.read()))
    shifted_lifts.verify(exceptions)
    lines=read()
    cases0=cases(exceptions)+[positive()]
    assert len(lines)==len(cases0)==7
    for j,(s,lim)in enumerate(cases0):
        f,g,a,b=sources(s,lim)
        x,y,w,z=lines[j]
        assert x==sha256(f).hexdigest() and y==sha256(g).hexdigest()
        first=list(map(int,w.split()[1:]))
        alt=list(map(int,z.splitlines()[-1].split()[1:]))
        assert len(first)==len(alt)==6 and [a,b]==alt[:2]
        assert first[4:]==alt[2:4]
        assert (first[3]>0)==(alt[4]>0)==(j==6)
        print('residue lift',j,lim,first[:4],alt)


def replay(cache):
    lines=read()
    for j,(s,lim)in enumerate(cases(tp.exceptions(tp.read()))+[positive()]):
        raw=sources(s,lim)
        for i,prog in enumerate(('erased_three','check_erased_three')):
            f=cache.folder/f'{prog}-input-{j}'
            f.write_bytes(raw[i])
            cache.job(prog+'-'+str(j),[cache.compile(prog)],stdin=f,
                      out=lines[j][2+i].encode())


if __name__=='__main__':verify()
