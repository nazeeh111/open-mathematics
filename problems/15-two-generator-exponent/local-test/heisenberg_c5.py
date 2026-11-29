"""Search/replay a GF(2) fourth-power dependence on the C5 coset graph.

Use "python3 heisenberg_c5.py search" to generate a certificate, and
"python3 heisenberg_c5.py verify" to replay its raw edge parity identity.
See heisenberg.md for the reduction to this finite test.
"""
from collections import deque
from pathlib import Path
from random import Random
import json,sys
from sylow import I,MUL,rank_two,setup,table
from split_tools import columns,trace_pair
hs,gg=setup(15360); gens=[(v,h,0) for v,h in gg]
def mul(x,y):
    v,h,t=x; w,k,s=y; hw=table[h][w]
    return v^hw,table[h][k],t^s^trace_pair(columns(v)[0],columns(hw)[1])
e=(0,I,0); grp=[e];paths={e:()}
for x in grp:
    for j,g in enumerate(gens):
        y=mul(x,g)
        if y not in paths:paths[y]=paths[x]+(j,);grp.append(y)
assert len(grp)==30720
t=(0,I,1);goal=(I,I,0);assert mul(goal,goal)==t
def ord_div4(x):
    y=mul(x,x);return mul(y,y)==e
bad=[q for q in grp if ord_div4(q) and not (q[1]==I and rank_two(q[0]))]
gen=(0,table[hs[0]][hs[1]],0);K=[e]
while (x:=mul(K[-1],gen))!=e:K.append(x)
assert len(K)==5
coset={}; reps=[]
for q in grp:
    if q not in coset:
        i=len(reps);reps.append(q)
        for k in K:coset[mul(k,q)]=i
assert len(reps)==6144
steps=[[coset[mul(q,g)] for g in gens] for q in reps]
edges=[[None]*3 for q in reps];vis={0};queue=deque([0])
while queue:
    i=queue.popleft()
    for j,k in enumerate(steps[i]):
        if k not in vis:vis.add(k);queue.append(k);edges[i][j]=0
n=0
for row in edges:
    for j,b in enumerate(row):
        if b is None:row[j]=1<<n;n+=1
assert n==12289
# A raw edge-chain replay retains even the spanning tree edges.
def power(i,q,raw=False):
    w=paths[q];r=0;i0=i
    for j in w*4:
        r^=(1<<(3*i+j)) if raw else edges[i][j];i=steps[i][j]
    assert i==i0
    return r
certificate=Path(__file__).with_name('heisenberg-c5-xor.json')
def rowval(spec,raw=False):
    typ,i,v,h,t=spec;q=(v,h,t)
    if typ=='fixed':
        assert q==goal
        return power(i,q,raw)^power(0,q,raw)
    assert typ=='bad' and ord_div4(q) and not(q[1]==I and rank_two(q[0]))
    return power(i,q,raw)
def verify(data):
    target=power(0,goal,True)
    for spec in data:target^=rowval(spec,True)
    assert target==0
    print('Verified raw edge XOR on',len(reps),'vertices:',len(data),'rows',flush=True)
def search():
    piv={};specs=[];rgen=Random(2049);target=power(0,goal)
    def reduce(v,r):
        while v and (entry:=piv.get(v.bit_length())) is not None:
            v^=entry[0];r^=entry[1]
        return v,r
    def insert(spec):
        v,r=reduce(rowval(spec),0)
        if v:
            r^=1<<len(specs);specs.append(spec)
            piv[v.bit_length()]=v,r
    for i in range(1,len(reps)):
        insert(('fixed',i,*goal))
    for j in range(1,180001):
        q=rgen.choice(bad);i=rgen.randrange(len(reps));insert(('bad',i,*q))
        if j%2000==0:
            v,r=reduce(target,0)
            print('sampled',j,'rank',len(piv),'residual',v.bit_count(),flush=True)
            if not v:
                data=[s for k,s in enumerate(specs) if (r>>k)&1]
                verify(data);certificate.write_text(json.dumps(data,separators=(',',':'))+'\n')
                return
    print('Inconclusive sampled test')
if __name__=='__main__':
    if sys.argv[1]=='search':search()
    else:
        assert sys.argv[1]=='verify'
        verify(json.loads(certificate.read_text()))
