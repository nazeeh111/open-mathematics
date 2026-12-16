"""Compare canonical states to the archived tuple windows. Direct ordinary checks
without packed lag equations at transition and later physical lengths."""
import audit, accel
from collections import defaultdict
import json
from pathlib import Path
short,long=audit.read_results()
def divide(a,b):
    q=0
    while a and a>=1<<(b.bit_length()-1):
        j=a.bit_length()-b.bit_length()
        q^=1<<j
        a^=b<<j
    return q,a

def packet_order(U,V):
    # Address each transfer subsequence exactly in low A-bit order, as in small.py.
    s=u=U|V
    if s.bit_count()%2: return 0
    v=int(bin(u)[:1:-1],2)
    while v: u,v=v,divide(u,v)[1]
    Q=divide(s,u)[0]
    a,r=divide(U,Q)
    assert r==0
    return a% (1<<((u.bit_length()+1)//2))

families={}
groups=defaultdict(list)
for line in Path('cover.dat').read_text().splitlines():
    name,w,t,*_=line.split()
    U=sum(1<<i for i,b in enumerate(t) if b=='A')
    V=sum(1<<i for i,b in enumerate(t) if b=='B')
    families[name]=(int(w),U,V)
    if name[0]=='f':
        y,b,s,i=map(int,name[1:].split('_'))
        groups[y,b,s].append((packet_order(U,V),name))
for g in groups:
    groups[g].sort(reverse=True)
    assert len({a for a,name in groups[g]})==len(groups[g])
for line in Path('pinned/small.jsonl').read_text().splitlines()[1:]:
    packet=json.loads(line)
    y=packet['gap']
    outcomes=[]
    canonical=0
    for b,s,kind,*records in packet['checks']:
        if kind!='transfer': continue
        _,name=groups[y,b,s].pop()
        outcomes+=list(short[name].values())
        canonical+=len(short[name])
        for root,(start,period) in zip([22,23],records):
            a,p,passed=long[name][root]
            assert root+2*start>=a and 2*period%p==0,(name,p,period)
            canonical+=len(passed)
            for k in range(root,root+2*(start+period),2):
                i=k if k<a else a+(k-a)%p
                if i in passed: outcomes.append(passed[i])
    assert len(outcomes)==packet['exact'] and max(outcomes)==packet['last']
    print('gap',y,'canonical',canonical,'packed window',len(outcomes),'last',max(outcomes),flush=True)
assert not any(groups.values())

audit.linear=accel.matrix
n=affine=0
for name,(w,U,V) in families.items():
    for k in [22,23,24,25,28,29,32,33]:
        start,period,passed=long[name][22+k%2]
        a,b=audit.grow(U,w,k-5),audit.grow(V,w,k-5)
        assert (a|b).bit_length()-1==k*w+(U|V).bit_length()-1-5*w
        if name[0]=='t':
            assert audit.colors(a|b)==[a]
        n+=1
        actual=audit.short(k,w,a,b,(2 if name[0]=='t' else 4)*w)
        predicted=passed.get(k if k<start else start+(k-start)%period)
        assert actual==predicted,(name,k,actual,predicted)
        affine+=int(actual is not None)
        if name in ('t23','t25','f2_2_6_0') and actual is not None:
            print('direct',name,k,'first failure at',actual,flush=True)
assert n == 536 and affine == 66
print('unprojected physical checks',n,'passing affine',affine)
