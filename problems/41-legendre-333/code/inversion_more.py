"""Check both modular searches for an inverted word at conductor 111.

The first 54 jobs with power 16 already occur in inversion.json.
The character margin there is independently covered by the census.
"""
from collections import Counter
from hashlib import sha256
from itertools import product
import json
import inversion as iv

if not __debug__:
    raise SystemExit("Run with assertions enabled.")

E=iv.E
BOOK='c589ac7a237398751b6ce4c7225c6c9f4bac21a65262b6dea35e385f3057c65a'
PRIMARY=(255297337,138294183)
SECOND=(1073740963,425148956,385690100)
TOTALS={16:((3,-1,-1),(-11,-5,17)),
        256:((11,-5,-5),(-13,5,9)),
        268:((-13,7,7),(-7,-3,11))}


def centers():
    # Take the singleton total of the first word at t=0, the other
    # totals there equal, and the second word's totals sorted.
    rows=Counter()
    partner={}
    for s,t in product(range(-21,22,2),repeat=2):
        if s+2*t!=1:continue
        for u,v in product(range(-21,22,2),repeat=2):
            w=1-u-v
            if not u<=v<=w<=21 or s*s+2*t*t+u*u+v*v+w*w!=446:continue
            for a,b,c in iv.COLS:
                if a+2*b!=1 or b!=c or (s-a)%6 or (t-b)%6:continue
                for d,e,f in iv.COLS:
                    if (u-d)%6 or (v-e)%6 or (w-f)%6:continue
                    k=next(j for j,z in TOTALS.items()if z==((s,t,t),(u,v,w)))
                    h=d+e+f
                    assert (a,b,c)==((3,-1,-1)if k==16 else (-1,1,1))
                    assert (d,e,f)==((1,1,-1)if k==16 else
                                    (-1,-1,h+2)if k==256 else (-1,h+2,-1))
                    assert sum(abs(i)==3 for i in (a,b,c,d,e,f))==1
                    rows[k,h]+=1
                    partner[k,h]=(d,e,f)
    assert rows==Counter({(16,1):1,(256,1):1,(256,-5):1,(268,1):1,(268,-5):1})
    return partner


def jobs():
    lines=(E/'six-three.pairs').read_text().splitlines()
    assert len(lines)==len(set(lines))==94
    start=sorted([iv.PALEY]+iv.margins())
    end=sorted(y for y in lines if y.split()[1][0]=='2')
    assert len(start)==55 and len(end)==27
    for k in TOTALS:
        for i,line in enumerate(start if k==16 else start+end):
            yield k,i,line


def expected(k,line,table):
    a,b=line.split()
    assert len(a)==6 and len(b)==13 and sum(map(int,a))==27
    h=2*int(b[0])-9
    assert h+3*sum(2*int(c)-9 for c in b[1:])==1
    u,v=TOTALS[k]
    f=table[k,h]
    t=(u[0]-(3 if k==16 else -1))//6
    d,e=[(v[j]-f[j])//3 for j in (0,1)]
    x=iv.counts(''.join(sorted(a)),True)
    y=iv.counts(''.join(sorted(b[1:])),False)
    return {m:(x[t,0,m],y.get((d,e,18-2*m),0)) for m in range(10) if (t,0,m)in x}


def examine(records,state=None):
    p,x=PRIMARY
    assert pow(x,111,p)==1 and sum(pow(x,i,p)for i in range(111))%p==0
    p,z,w=SECOND
    assert pow(w,3,p)==pow(z,37,p)==1
    assert sum(pow(z,k,p)for k in range(37))%p==sum(pow(w,k,p)for k in range(3))%p==0
    original=iv.read()
    table=centers()
    sums=Counter()
    for (k,i,line),record in zip(jobs(),records,strict=True):
        assert len(record)==(1 if k==16 else 2)
        primary=original.get(line) if k==16 else record[0]
        goal=expected(k,line,table)
        assert goal
        if primary is None:assert k==16 and line==iv.PALEY
        h=2*int(line.split()[1][0])-9
        if k!=16:
            for a,b in goal.values():
                for label,n in zip(('lists','first','second','pairs'),(1,a,b,a*b)):
                    sums[k,h,label]+=n
        for j,lines in enumerate((primary,record[-1])):
            if lines is None:continue
            prev=0
            for m,t in zip(sorted(goal),lines,strict=True):
                tag,l,a,b,r,hits=t.split()
                assert tag=='split' and int(l)==m and int(hits)==0
                assert (int(a),int(b))==goal[m]
                assert prev<=int(r)<=prev+int(a)*int(b)
                prev=int(r)
            sums[k,h,'cyclic' if j==0 else 'separate']+=prev
            if state is not None and (k!=16 or j==1):
                label=f'inverted-111-{k}-{i}-{j}'
                f=state.folder/(label+'.in')
                f.write_text(f'{k} {line}\n')
                stem='check_inversion' if j else 'inversion_more'
                state.job(label,[state.compile(stem)],stdin=f,out=('\n'.join(lines)+'\n').encode())
    return sums


def verify(state=None):
    raw=(E/'inversion-more.json').read_bytes()
    assert sha256(raw).hexdigest()==BOOK
    totals=examine(json.loads(raw),state)
    for k,h in sorted(centers()):
        print('Inversion at 111',k,h,{name:n for (a,b,name),n in totals.items() if (a,b)==(k,h)})
    return totals


if __name__=='__main__':verify()
