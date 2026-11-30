"""Bounded GR(4,2) restriction to two A4 point stabilizers and GL2 columns."""
from collections import Counter
from functools import lru_cache
from pathlib import Path
from random import Random
import sys
import json
sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from sylow import I, table, MUL, rank_two, mul, setup

def det(x):
    return MUL[x&3][x>>6] ^ MUL[(x>>2)&3][(x>>4)&3]

def inv(x):
    return (x>>6) | (x&60) | ((x&3)<<6)

def build(a,b,e,distinct):
    left = [s for s in range(256) if det(s)==1 and not (s&48)]
    right = [table[table[20][s]][20] for s in left] if distinct else left
    assert len(left)==len(right)==12
    log={1:0,2:1,3:2}
    L={s:(a*log[s&3])%3 for s in left}
    R={s:(b*log[(s>>6) if distinct else (s&3)])%3 for s in right}
    S=[s for s in range(256) if det(s)==1]
    gl=[s for s in range(256) if det(s)]
    reps=[]; rid={}; rphase={}
    for h in S:
        if h not in rid:
            r=len(reps);reps.append(h)
            for t in right:
                hh=table[h][t];rid[hh]=r;rphase[hh]=R[t]
    assert len(reps)==5
    shape={}; phase={}; pairs=[]
    for i in range(65536):
        if i in shape:continue
        x,y=divmod(i,256)
        os={table[x][c]*256+table[y][c]:(2*e*log[det(c)])%3 for c in gl}
        if len(os)<180:
            for k in os:shape[k]=-1
        else:
            n=len(pairs);pairs.append((x,y))
            for k,val in os.items():shape[k]=n;phase[k]=val
    # Look up the GR coefficient for a normalized singleton or pair, in the
    # basis 1,omega, with omega^2=-1-omega. exp ranges over roots (-omega)^j.
    assigns={};nv=0
    for n,(x,y) in enumerate(pairs):
        for h in reps:
            for d in S:
                orig=(n,h,d)
                if orig in assigns:continue
                diag=x==y and d==I
                orb={}
                conflicts=set()
                for s,sp in L.items():
                    X,Y=table[s][x],table[s][y]
                    H=table[s][h]
                    D=table[table[s][d]][inv(s)]
                    for xx,yy,hh,dd,sign in ((X,Y,H,D,0),(Y,X,table[D][H],inv(D),0 if diag else 1)):
                        k=xx*256+yy
                        p=(sp-phase[k]-rphase[hh])%3
                        key=shape[k],reps[rid[hh]],dd
                        if key in orb:conflicts.add((sign^orb[key][0],(p-orb[key][1])%3))
                        orb[key]=sign,p
                dead=any(p for _,p in conflicts)
                even=(1,0) in conflicts
                var=nv
                if not dead:nv+=1
                for key,(sg,p) in orb.items():assigns[key]=(-1,0,0) if dead else (var,(-2 if sg else 2) if even else (-1 if sg else 1),p)
    @lru_cache(maxsize=350000)
    def term(x,h,y,k):
        code=x*256+y;n=shape[code]
        if n<0:return -1,0,0
        d=table[k][inv(h)]
        var,f,p=assigns[n,reps[rid[h]],d]
        return var,f,(p+phase[code]+rphase[h])%3
    return nv,term

def run():
    a,b,e=map(int,sys.argv[1:4]);distinct=sys.argv[4]=='distinct'
    rounds=int(sys.argv[5]);nv,term=build(a,b,e,distinct)
    print('vars',nv,'weights',a,b,e,'distinct',distinct,flush=True)
    G=[(0,I)];ids={G[0]:0}
    generators = setup(15360)[1]
    for x in G:
        for g in generators:
            t=mul(x,g)
            if t not in ids:ids[t]=len(G);G.append(t)
    bad=[x for x in G if mul(mul(x,x),mul(x,x))==G[0] and (x[1]!=I or not rank_two(x[0]))]
    rng=Random(204923)
    def row(q,tag,i,j):
        u=[i];v=[j]
        for _ in range(3):
            u.append(mul(q,u[-1]));v.append(mul(q,v[-1]))
        r=Counter()
        def add(x,y,n,diag=False):
            if x==y and not diag:return
            k,c,p=term(*x,*y)
            if c:
                c*=n
                if p!=1:r[k]+=c if p==0 else -c
                if p!=0:r[k+nv]+=c if p==1 else -c
        if tag in ('one','two'):
            n=1 if tag=='one' else 2
            for x in u:add(x,x,n,True)
            for k in range(4):
                for l in range(k+1,4):add(u[k],u[l],n*n)
        elif tag=='mixed':
            for k in range(4):
                add(u[k],v[k],1)
                for l in range(k+1,4):
                    add(u[k],v[l],1);add(v[k],u[l],1)
        elif tag=='central':
            for k in range(4):add(u[k],v[k],2)
        else:
            for k in range(4):add(u[k],j,2)
        return r
    def planes(r,rotate):
        if rotate:
            s=Counter()
            for k,c in r.items():
                if k<nv:s[k+nv]+=c
                else:s[k-nv]-=c;s[k]-=c
            r=s
        l=h=0
        for k,c in r.items():
            if c&1:l|=1<<k
            if c&2:h|=1<<k
        return l,h
    piv={};even={};nodes=[]
    def push(n):
        nodes.append(n);return len(nodes)-1
    def reduce(l,h,source=None):
        used=[]
        def expr():
            j=push(source)
            for k in used:j=push(('sum',j,k))
            return j
        while l:
            i=l.bit_length();p=piv.get(i)
            if p is None:
                if source is not None:
                    j=expr();piv[i]=(l,h,j);reduce(0,l,('double',j))
                return True,used
            x,y,j=p;used.append(j);h ^= y^(l&x);l^=x
        while h:
            i=h.bit_length();p=even.get(i)
            if p is None:
                if source is not None:even[i]=(h,expr())
                return True,used
            v,j=p;used.append(j);h^=v
        return False,used
    def evidence(used):
        counts=Counter(used);leaves=Counter()
        for j in reversed(range(len(nodes))):
            k=counts[j]%4
            if not k:continue
            n=nodes[j]
            if n[0]=='sum':counts[n[1]]+=k;counts[n[2]]+=k
            elif n[0]=='double':counts[n[1]]+=2*k
            else:leaves[n]+=k
        data=[[k%4,*n] for n,k in leaves.items() if k%4]
        l=h=0
        for k,tag,q,i,j,rot in data:
            assert G[q] in bad
            x,y=planes(row(G[q],tag,G[i],G[j]),rot)
            for _ in range(k):h^=y^(l&x);l^=x
        assert (l,h)==goal
        file=Path(__file__).with_name(f'a4-gr4-{a}{b}{e}-{"distinct" if distinct else "same"}.json')
        file.write_text(json.dumps(data,separators=(',',':'))+'\n')
        return len(data)
    goal=planes(row((I,I),'one',G[0],G[0]),False)
    for it in range(1,rounds+1):
        q=rng.choice(bad);i=rng.choice(G);j=rng.choice(G)
        if rng.randrange(4)==0:j=(j[0],i[1])
        if rng.randrange(6)==0:i=G[0]
        if rng.randrange(6)==0:j=G[0]
        tag=rng.choice(('one','one','mixed','mixed','two','central','shear'))
        r=row(q,tag,i,j)
        for rotation in (False,True):reduce(*planes(r,rotation),(tag,ids[q],ids[i],ids[j],rotation))
        if it%1000==0:
            rem,tr=reduce(*goal)
            if not rem:
                print('target eliminated at',it,'rows; ranks',len(piv),len(even),'evidence terms',evidence(tr),flush=True);return
            if it%5000==0:print('sampled',it,'ranks',len(piv),len(even),flush=True)
    print('bounded test incomplete',flush=True)
if __name__=='__main__':run()
