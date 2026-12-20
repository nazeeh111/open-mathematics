"""Reconcile every entry of the two exact transcripts and check the example hypotheses."""
from math import comb, factorial
from itertools import combinations
from pathlib import Path


if not __debug__:
    raise RuntimeError('Assertions must be enabled')

def bits(s):
    while s:
        t=s&-s
        yield t.bit_length()-1
        s-=t
def mask(s): return sum(1<<v for v in s)
def labels(s): return tuple(bits(s))

def parse():
    graphs=[]
    marked={}
    for lineno,ln in enumerate(Path('extreme-count.txt').read_text().splitlines(),1):
        a=ln.split()
        if a[0]=='order':
            assert a[2]=='prime' and a[4]=='connectivity' and a[6:8]==['fewest','shortcuts'] and len(a)==9
            G={'line':lineno,'n':int(a[1]),'prime':int(a[3]),'conn':int(a[5]),'shortcut':int(a[8]),'swaps':{},'where':{}}
            graphs.append(G)
        elif a[0] in ('rows','scores'): G[a[0]]=list(map(int,a[1:]))
        elif a[0]=='cycles': G['C']=int(a[1])
        elif a[0]=='tail': assert ln=='tail head forward backward change new_total'
        elif a[0]=='decreasing':
            assert a[0::2]==['decreasing','equal','increasing']
            G['summary']=tuple(map(int,a[1::2]))
        elif a[0]=='marked':
            assert a[3::2]==['inside','leaving','excess']
            u=int(a[1])
            assert u not in marked
            marked[u]=(a[2],*map(int,a[4::2]))
        else:
            i,j,f,r,d,z=map(int,a)
            assert (i,j) not in G['swaps']
            G['swaps'][i,j]=(f,r,d,z)
            G['where'][i,j]=lineno
    assert [G['n'] for G in graphs]==[19,20,20]
    assert sorted(marked)==[127,191]
    return graphs,marked

def construct():
    blocks=[list(range(9)),list(range(9,12)),list(range(12,19))]
    edges=set()
    for c,V in enumerate(blocks):
        W=blocks[(c+1)%3]
        for r,u in enumerate(V):
            for v in W: edges.add((u,v))
            for d in range(1,1+len(V)//2): edges.add((u,V[(r+d)%len(V)]))
    for i,j in [(12,7),(9,12)]:
        edges.remove((i,j))
        edges.add((j,i))
    yield edges
    for winners in [set(range(7)),{0,1,2,3,4,5,7}]:
        yield edges|{(19,i) if i in winners else (i,19) for i in range(19)}

def module_test(A):
    full=(1<<len(A))-1
    proper=0
    for S in range(1,full):
        if S.bit_count()==1: continue
        proper+=1
        out=full^S
        while out:
            i=(out&-out).bit_length()-1
            if A[i]&S not in (0,S): break
            out &= out-1
        else: raise AssertionError(('module',labels(S)))
    return proper

def cuts(A):
    n=len(A)
    incoming=[mask(u for u in range(n) if v in bits(A[u])) for v in range(n)]
    def stuck(adj,S):
        seen=todo=S&-S
        while todo:
            i=(todo&-todo).bit_length()-1
            fresh=adj[i]&S&~seen
            seen|=fresh
            todo=(todo&(todo-1))|fresh
        return S^seen
    for k in range(5):
        bad=[]
        for D in combinations(range(n),k):
            rem=((1<<n)-1)^mask(D)
            m1=stuck(A,rem)
            m2=stuck(incoming,rem)
            if m1|m2: bad.append((D,labels(m1),labels(m2)))
        if bad: return k,bad
    raise AssertionError('connectivity greater than 4')

graphs,marked=parse()
direct=[{} for _ in graphs]
bases={}
aggregate={}
for ln in Path('extreme-direct.txt').read_text().splitlines():
    tag,*a=ln.split()
    if tag=='paths':
        u,i,x,y=map(int,a)
        assert (u,i) not in aggregate
        aggregate[u,i]=(x,y)
    elif tag=='base':
        t,C=map(int,a)
        assert t not in bases
        bases[t]=C
    elif tag=='swap':
        t,i,j,z,new=map(int,a)
        assert (i,j) not in direct[t-1]
        direct[t-1][i,j]=(z,new)
    else: raise ValueError(tag)

for t,(G,E) in enumerate(zip(graphs,construct(),strict=True),1):
    n=G['n']
    V=range(n)
    A=G['rows']
    assert len(A)==n
    assert all((0<=A[i]<1<<n) and not (A[i]>>i)&1 for i in V)
    assert all(((i,j) in E)!=((j,i) in E) for i,j in combinations(V,2))
    assert E=={(i,j) for i in V for j in bits(A[i])}==G['swaps'].keys()
    assert [x.bit_count() for x in A]==G['scores']
    assert len(E)==comb(n,2)
    nshortcut={e:sum((e[0],k) in E and (k,e[1]) in E for k in V) for e in E}
    assert min(nshortcut.values())==G['shortcut']==0
    triangle=next((i,j,k) for i in V for j in V for k in V if (i,j) in E and (j,k) in E and (k,i) in E)
    print('Graph',t,'order',n,'triangle',triangle,'zero shortcuts',sorted(e for e,c in nshortcut.items() if c==0))
    checked=module_test(A)
    assert G['prime']==1
    assert checked==(1<<n)-n-2
    k,bad=cuts(A)
    assert k==G['conn']==4 and any(row[0]==(7,9,10,11) for row in bad)
    print('    proper subsets tested',checked,'deletions <4',sum(comb(n,j) for j in range(k)),'cuts at 4',len(bad),'first (cut, not reached from least, cannot reach least)',bad[0])
    swaps=G['swaps']
    assert all(f>=1 and r>=1 and f-1-r==d and z==G['C']+d for f,r,d,z in swaps.values())
    ss=tuple(sum((d>0)-(d<0)==x for f,r,d,z in swaps.values()) for x in [-1,0,1])
    assert ss==G['summary']
    assert all(swaps[e][2]<0 for e,c in nshortcut.items() if not c)
    extreme=sorted(E,key=lambda e:swaps[e][3])
    print('    C',G['C'],'summary',ss,'min/max',[(e,swaps[e][2:],G['where'][e]) for e in [extreme[0],extreme[-1]]])
    assert G['C']==bases[t]
    fresh=direct[t-1]
    assert fresh.keys()==E
    for e,(z,new) in fresh.items():
        old=bases[t]-(z-new)
        assert (new+1,old,z-bases[t],z)==swaps[e],(t,e,swaps[e],z,new)
    print('    direct swaps checked',len(fresh))

assert len(aggregate)==38
G=graphs[0]
V=set(range(19))
P={(i,i):1 for i in V}
for (i,j),(f,r,d,z) in G['swaps'].items(): P[i,j],P[j,i]=f,r
assert len(P)==19**2
for m,H,extension in zip((127,191),('H1','H2'),graphs[1:],strict=True):
    U=set(bits(m))
    assert len(U)==7
    d=[G['scores'][v] for v in sorted(U)]
    assert min(d)==7 and ((max(d)==7)==(H=='H1'))
    assert extension['rows'][19]==m and min(extension['scores'])==7
    print(H,'U',sorted(U),'degrees',d)
    X=Y=0
    for v in sorted(V):
        x,y=aggregate[m,v]
        assert x==sum(P[i,v] for i in U)
        assert y==sum(P[v,j] for j in V-U)
        if v in U:
            X+=x
            Y+=y
            i,j=19,v
            delta=x-1-y
            if H=='H1': assert delta>0
            pred=sorted(i1 for i1 in U if (i1,v) in G['swaps'])
            outside=sorted(j1 for j1 in V-U if (v,j1) in G['swaps'])
            k=len(pred)
            assert k>0 and len(outside)>=k+1
            W=lambda w:P[v,w]+P[w,v]
            assert delta==sum(map(W,pred))-sum(map(W,outside))
            heavy=[(i1,j1) for i1 in pred for j1 in outside if k*W(i1)>=(k+1)*W(j1) and W(i1)>W(j1)>0]
            assert heavy and (pred[0],9) in heavy
            print('    v',v,'marked predecessors',pred,'entry',x,'exit',y,'delta',delta,'heavy witness',heavy[:1])
        else:
            i,j=v,19
            delta=y-1-x
        f,r,dd,z=extension['swaps'][i,j]
        assert (f,r)==((x,y) if v in U else (y,x))
        assert delta==dd
    assert Y==sum(aggregate[m,v][0] for v in V-U)
    assert X>Y+7
    assert marked[m]==(H,X,Y,X-7-Y)
    assert extension['C']==G['C']+Y
    assert sum(extension['swaps'][19,v][2] for v in U)==X-Y-7
    print('    X',X,'Y',Y,'RHS',Y+7,'excess',X-Y-7)
for n in (19,20):
    pbound=sum(factorial(n-2)//factorial(d) for d in range(n-1))
    cbound=sum(comb(n,k)*factorial(k-1) for k in range(3,n+1))
    print('bounds',n,pbound,cbound)
    assert cbound+pbound<2**63 and 7*12*pbound<2**63
assert len(bases)==3 and sum(map(len,direct))==551
print('Verified all 551 individual reversals by direct counts.')
