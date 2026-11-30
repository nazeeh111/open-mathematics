"""Universal regular-orbit split class-two, exponent-eight local test."""
from collections import deque
from pathlib import Path
import json,sys
import permutation as pm
from sylow import I,setup,mul,rank_two

def run(size, export=False):
    _,gens=setup(size);e=(0,I);G=[e];idx={e:0}
    for x in G:
        for g in gens:
            y=mul(x,g)
            if y not in idx:idx[y]=len(G);G.append(y)
    assert len(G)==size;pm.N=size;D=size*(size+1)//2
    per=[[idx[mul(g,x)] for x in G] for g in G]
    inv=[a.index(0) for a in per]
    steps=[];conj=[]
    for g in gens:
        k=idx[g]
        steps.extend((per[k],[idx[mul(x,g)] for x in G]))
        conj.extend(([per[per[k][q]][inv[k]] for q in range(size)],list(range(size))))
    bad=[i for i,x in enumerate(G) if mul(mul(x,x),mul(x,x))==e and (x[1]!=I or not rank_two(x[0]))]
    # Pick one representative per conjugacy class of bad elements.
    reps=[];seen=set()
    for q in bad:
        if q in seen:continue
        reps.append(q);todo=[q];seen.add(q)
        for a in todo:
            for p in conj[::2]:
                if p[a] not in seen:seen.add(p[a]);todo.append(p[a])
    target=pm.power(per[idx[I,I]],[(0,1)])
    def get(spec):
        tag,q,i,j=spec
        if tag=='shear':
            seq=[i]
            for _ in range(3):seq.append(per[q][seq[-1]])
            h=0
            for k in seq:
                if k!=j:h^=1<<pm.central(min(j,k),max(j,k))
            return (0,h)
        word={'one':[(i,1)],'two':[(i,2)],'pair':[(i,1),(j,1)],
              'comm':[(i,-1),(j,-1),(i,1),(j,1)]}[tag]
        return pm.power(per[q],word)
    units={};evens={};accepted=[];qwork=deque()
    def red(v,put=False):
        l,h=v
        while l:
            k=l.bit_length();r=units.get(k)
            if r is None:
                if put:units[k]=l,h;red((0,l),True)
                return True
            l,h=pm.plus((l,h),r)
        while h:
            k=h.bit_length();s=evens.get(k)
            if s is None:
                if put:evens[k]=h
                return True
            h^=s
        return False
    def consider(s):
        qwork.append(s)
        while qwork:
            spec=qwork.popleft()
            if not red(get(spec),True):continue
            accepted.append(spec)
            tag,q,i,j=spec
            for a,b in zip(steps,conj):qwork.append((tag,b[q],a[i],a[j]))
    for n,q in enumerate(reps,1):
        for tag in ('one','two'):consider((tag,q,0,0))
        for j in range(size):
            for tag in ('pair','comm','shear'):consider((tag,q,0,j))
        if not red(target):
            print('ELIMINATED',size,'after',n,'classes',len(units),len(evens),flush=True)
            Path(__file__).with_name(f'regular-{size}.json').write_text(json.dumps(accepted,separators=(',',':'))+'\n');return
        print('class',n,'of',len(reps),'ranks',len(units),len(evens),flush=True)
    residual=target[1]
    while residual and residual.bit_length() in evens:residual^=evens[residual.bit_length()]
    assert residual
    f=1<<(residual.bit_length()-1)
    for k,row in sorted(evens.items()):
        if (f&row).bit_count()%2:f^=1<<(k-1)
    h=0
    for k,(a,b) in sorted(units.items()):
        tally=(a&f).bit_count()
        assert not tally%2
        rhs=(tally//2+(b&f).bit_count()+(a&h).bit_count())%2
        if rhs:h^=1<<(k-1)
    def evaluate(row):
        a,b=row
        return ((a&f).bit_count()+2*((b&f).bit_count()+(a&h).bit_count()))%4
    if export:return [v for _,v in sorted(evens.items())]
    assert evaluate(target)==2
    assert not any(evaluate(v) for v in units.values())
    assert not any(evaluate((0,v)) for v in evens.values())
    Path(__file__).with_name(f'local-dual-{size}.json').write_text(json.dumps([hex(f),hex(h)])+'\n')
    print('SURVIVES full local regular test',size,'ranks',len(units),len(evens),'of',D,flush=True)
if __name__=='__main__':run(int(sys.argv[1]))
