"""Exact fillings and port-constrained cycles for simultaneous alignments."""
from itertools import combinations,product
from functools import lru_cache
from collections import Counter,defaultdict
N='pxyzabcdef'
def code(f):return ''.join(sorted(f))
def forms(P):
    @lru_cache(None)
    def D(a,b,c,d):
        u,v,w,t=(P[h]for h in (a,b,c,d))
        x,y,z=(v[i]-u[i] for i in range(3))
        X,Y,Z=(w[i]-u[i] for i in range(3))
        U,V,W=(t[i]-u[i] for i in range(3))
        return x*(Y*W-Z*V)+y*(Z*U-X*W)+z*(X*V-Y*U)
    return D
def points():
    p={'p':(0,0,0)}
    for chars,row in [('xyz',(100,0,0)),('abc',(135,0,-50)),('def',(126,-40,0))]:
        for j in chars:
            p[j]=row;row=row[-1:]+row[:-1]
    return p
R=['xya','yae','yeb','yzb','zbf','zfc','zxc','xcd','xda']
red='xyz'
pull=[code('p'+t)for t in R+[red]]
def shell(old,D):
    contour={}
    for t in old:
        for x in t:
            f=t.replace(x,'')
            s=1 if D(*f,x)>0 else -1
            if f in contour:
                assert contour.pop(f)==-s
            else:contour[f]=s
    return contour

def enum(P,old):
    D=forms(P)
    vertices=''.join(sorted(set(''.join(old))))
    target=sum(abs(D(*t)) for t in old)
    frontier=shell(old,D)
    cells=[''.join(t)for t in combinations(vertices,4) if D(*t)]
    vol={t:abs(D(*t))for t in cells}
    facets={t:{t.replace(x,''):1 if D(*t.replace(x,''),x)>0 else -1 for x in t}for t in cells}
    incident=defaultdict(set)
    for t,F in facets.items():
        for f,s in F.items():incident[f,s].add(t)
    good={t:set(cells)-{t}for t in cells}
    for V in combinations(vertices,5):
        coeff={j:(-1)**i*D(*(k for k in V if k!=j))for i,j in enumerate(V)}
        A={x for x,s in coeff.items() if s>0}
        B={x for x,s in coeff.items() if s<0}
        if not A:continue
        left={t for t in cells if A<=set(t)}
        right={t for t in cells if B<=set(t)}
        for t in left:good[t]-=right
        for t in right:good[t]-=left
    def extend(F,possible,used,v):
        if not F:
            assert v==target
            yield tuple(sorted(used))
            return
        if v>=target:return
        cand=min((possible&incident[f,s]for f,s in F.items()),key=len)
        for t in sorted(cand):
            H=F.copy()
            for f,s in facets[t].items():
                if f in H:
                    if H.pop(f)!=s:break
                else:H[f]=-s
            else:
                yield from extend(H,possible&good[t],used+[t],v+vol[t])
    yield from extend(frontier,set(cells),[],0)
def owner(cells,f):
    return next(i for i,t in enumerate(cells)if set(f)<=set(t))
def paths(C,A=None,B=None,cycle=False,demands=()):
    V=set(range(len(C)))
    adj=[{j for j,u in enumerate(C)if len(set(t)&set(u))==3}for t in C]
    begin=owner(C,A) if A else 0
    end=owner(C,B) if B else None
    req=[set()for i in V]
    for a,b in demands:
        i,j=owner(C,a),owner(C,b)
        if i!=j:
            if i not in adj[j]:return
            req[i].add(j);req[j].add(i)
    def run(path,rest):
        v=path[-1]
        if not rest:
            if (not cycle or begin in adj[v]) and (end is None or v==end):
                if all(req[w]<={path[k-1],path[(k+1)%len(C)]}for k,w in enumerate(path)):
                    yield tuple(C[i]for i in path)
            return
        if v==end:return
        for j in adj[v]&rest:
            if len(path)>1 and not req[v]<={path[-2],j}:continue
            yield from run(path+[j],rest-{j})
    yield from run([begin],V-{begin})
def verify():
    P=points();D=forms(P);f=shell(pull,D)
    assert len(f)==16
    for t,h in f.items():
        assert all(D(*t,x)*h>0 for x in P if x not in t)
    print('coplanar', [''.join(t)for t in combinations(N,4)if not D(*t)])
    for x,a,b in [('x','pzc','pya'),('y','pxa','pzb'),('z','pyb','pxc')]:
        fillings=list(enum(P,[t for t in pull if x in t]))
        print(x,len(fillings),Counter(map(len,fillings)),sum(any(paths(m,a,b))for m in fillings))
    demands=[('p'+t[1:],t)for t in R if len(set(t)&set('xyz'))==1]
    tally=Counter();best={}
    for C in enum(P,pull):
        tally['fillings']+=1
        for name,D0 in [('ordinary',()),('rungs',demands)]:
            seq=next(paths(C,cycle=True,demands=D0),None)
            if seq:
                tally[name]+=1
                preserved=len(set(C)&set(pull))
                key=(preserved,-len(C))
                if name not in best or key>best[name][0]:
                    best[name]=(key,seq)
    print(tally,best)
if __name__=='__main__':verify()
