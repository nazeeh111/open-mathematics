"""Symmetry-restricted dual-character test for the full regular kernel."""
from pathlib import Path
from random import Random
from collections import Counter
import sys,json
sys.path.insert(0,str(Path(__file__).resolve().parents[2]))
from sylow import I,table,setup,mul,rank_two,MUL
from split_tools import columns
def rank(a):return 2 if rank_two(a) else 1 if a else 0
class Orbits:
    def __init__(self,special=False):
        self.special=special;self.nsingle=5 if special else 3
        S=[s for s in range(256) if (MUL[s&3][s>>6]^MUL[s>>2&3][s>>4&3])==1]
        GL=S if special else [c for c in range(256) if rank_two(c)]
        self.inv={h:next(k for k in S if table[h][k]==I) for h in S}
        # Simultaneous right multiplication groups the stacked matrices by
        # their common column span, including rank zero and one.
        self.span=span=[-1]*65536;creps=[]
        for a in range(256):
            for b in range(256):
                if span[a*256+b]!=-1:continue
                n=len(creps);creps.append((a,b))
                for c in GL:span[table[a][c]*256+table[b][c]]=n
        assert len(creps)==(1157 if special else 443)
        keys={};representatives=[]
        for n,(a,b) in enumerate(creps):
            for h in S:
                if (n,h) in keys:continue
                g=len(representatives);representatives.append((a,b,h))
                for s in S:
                    nh=table[table[s][h]][self.inv[s]]
                    keys[span[table[s][a]*256+table[s][b]],nh]=g
        self.reps=[];assign={};self.selfdual=set();self.ordered=len(representatives)
        for g,(a,b,h) in enumerate(representatives):
            if g in assign:continue
            sw=keys[span[b*256+a],self.inv[h]]
            if h==I and a==b:assign[g]=(0,0);continue
            k=len(self.reps)+self.nsingle;self.reps.append((a,b,h));assign[g]=(k,1);assign[sw]=(k,-1)
            if g==sw:assign[g]=(k,2);self.selfdual.add(k)
        self.pt={key:assign[value] for key,value in keys.items()}
    def B(self,i,j):
        a,h=i;b,k=j
        return self.pt[self.span[a*256+b],table[k][self.inv[h]]]
def setup_group():
    _,gens=setup(15360);e=(0,I);G=[e];indices={e:0}
    for x in G:
        for g in gens:
            y=mul(x,g)
            if y not in indices:indices[y]=len(G);G.append(y)
    bad=[i for i,x in enumerate(G) if mul(mul(x,x),mul(x,x))==e and (x[1]!=I or not rank_two(x[0]))]
    return G,indices,bad
def row(orb,G,q,tag,i,j):
    h=G[q];e=(0,I);t=mul(h,h)
    pw=[e,h,t,mul(h,t)];u=[mul(k,G[i]) for k in pw];v=[mul(k,G[j]) for k in pw]
    values=Counter()
    def b(a,c,f=1):
        k,n=orb.B(a,c)
        if n:values[k]+=f*n
    if tag in ('one','two'):
        c=1 if tag=='one' else 2
        for a in u:
            v=a[0]; d=MUL[v&3][v>>6]^MUL[v>>2&3][v>>4&3]
            k=1+d if orb.special and d else rank(v)
            values[k]+=c
        for k in range(4):
            for l in range(k+1,4):b(u[k],u[l],c*c)
    elif tag=='mixed':
        for k in range(4):b(u[k],v[k])
        for k in range(4):
            for l in range(k+1,4):
                b(u[k],v[l]);b(v[k],u[l])
    elif tag=='central':
        for a,c in zip(u,v):b(a,c,2)
    elif tag=='shear':
        for a in u:b(a,G[j],2)
    else:raise ValueError(tag)
    l=hi=0
    for k,x in values.items():
        if x&1:l|=1<<k
        if x&2:hi|=1<<k
    return l,hi
def run():
    special='--special-columns' in sys.argv;orb=Orbits(special);G,idx,bad=setup_group()
    print('ordered',orb.ordered,'pair vars',len(orb.reps),'selfdual',len(orb.selfdual),'singleton vars',orb.nsingle,flush=True)
    goal=row(orb,G,idx[I,I],'one',0,0)
    piv={};evens={};nodes=[]
    def node(n):nodes.append(n);return len(nodes)-1
    def add(x,y):return x[0]^y[0],x[1]^y[1]^(x[0]&y[0])
    def reduce(x):
        l,h=x;used=[]
        while l and (p:=piv.get(l.bit_length())) is not None:
            a,j=p;used.append(j);l,h=add((l,h),a)
        if not l:
            while h and (p:=evens.get(h.bit_length())) is not None:
                v,j=p;used.append(j);h^=v
        return (l,h),used
    def put(v,spec):
        (l,h),tr=reduce(v)
        if not(l or h):return
        j=node(spec)
        for k in tr:j=node(('sum',j,k))
        if l:piv[l.bit_length()]=((l,h),j);put((0,l),('double',j))
        else:evens[h.bit_length()]=h,j
    def check():
        r,tr=reduce(goal)
        if any(r):return False
        assert not goal[0]
        cnt=[0]*len(nodes);leaves=Counter()
        for j in tr:cnt[j]+=1
        for i in reversed(range(len(nodes))):
            c=cnt[i]%4
            if not c:continue
            s=nodes[i]
            if s[0]=='sum':cnt[s[1]]+=c;cnt[s[2]]+=c
            elif s[0]=='double':cnt[s[1]]+=2*c
            else:leaves[s]=(leaves[s]+c)%4
        data=[[n,*s] for s,n in leaves.items() if n and not (n==2 and s[0] in ("central","shear"))]
        total=(0,0)
        for n,tag,q,i,j in data:
            assert q in bad
            for _ in range(n):total=add(total,row(orb,G,q,tag,i,j))
        assert total==goal
        Path(__file__).with_name('special-invariant.json' if special else 'invariant.json').write_text(json.dumps(data,separators=(',',':'))+'\n')
        print('ELIMINATED in symmetric ansatz; verified',len(data),'rows; ranks',len(piv),len(evens),flush=True)
        return True
    rng=Random(2049)
    for it in range(1,50001):
        q=rng.choice(bad);i=rng.randrange(len(G));j=rng.randrange(len(G))
        # Include pairs with equal group coordinates or common matrix columns,
        # which uniformly random pairs visit less frequently.
        if rng.randrange(4)==0:j=idx[G[j][0],G[i][1]]
        if rng.randrange(6)==0:i=0
        if rng.randrange(6)==0:j=0
        tag=rng.choice(['one','one','mixed','mixed','two','central','shear'])
        v=row(orb,G,q,tag,i,j);put(v,(tag,q,i,j))
        if it%1000==0:
            if check():return
            if it%5000==0:print('sampled',it,'ranks',len(piv),len(evens),flush=True)
    print('Restricted dual test incomplete')
if __name__=='__main__':run()
