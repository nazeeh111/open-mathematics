"""Check the scope of completed sign-lift searches, plus the rejection ledger.

Unrank each rejected word directly from the margins. No tables of
trigonometric values, circle test, C++ orbit generator or C++ hash are used.
"""
from functools import cache
from itertools import product
from math import prod
from pathlib import Path
import json

from lift import check, demand, project
from six import sequence

E=Path(__file__).resolve().parents[1]/'evidence'
SIZE=333
SIGN=(-1,1)
GROUP={1,10,26}
MASK=(1<<SIZE)-1


class Block:
    def __init__(self,x,r,t):
        # The sequence of representatives determines only the ranking.
        groups=[{0}]+[{h*pow(2,k,37)%37 for h in GROUP} for k in range(12)]
        demand(set.union(*groups)==set(range(37)))
        self.positions=[]
        self.choices=[]
        self.sizes=[]
        for g in groups:
            pos=[[i for i in range(t+3*k,333,9) if i%37 in g] for k in range(3)]
            demand(all(len(a)==len(g) for a in pos))
            totals={r[i%111] for s in pos for i in s}
            demand(len(totals)==1)
            signs=[v for v in product(SIGN,repeat=3) if sum(v) in totals]
            if len(g)==1:
                signs=[v for v in signs if all((u-w)%6==0 for u,w in zip(x[t::3],v))]
            self.positions.append(pos)
            self.sizes.append(len(g))
            self.choices.append(signs)
        self.target=tuple(x[t::3])

        @cache
        def ways(j,goal):
            if j==len(groups):return int(goal==(0,0,0))
            return sum(ways(j+1,self.remainder(j,goal,s)) for s in self.choices[j])
        self.ways=ways
        self.count=ways(0,self.target)
        self.known={}

    def remainder(self,j,g,s):
        return tuple(a-self.sizes[j]*b for a,b in zip(g,s))

    def negative(self,idx):
        if idx in self.known:return self.known[idx]
        demand(0<=idx<self.count)
        q=idx
        goal=self.target
        bits=0
        for j,L in enumerate(self.choices):
            for s in L:
                target=self.remainder(j,goal,s)
                m=self.ways(j+1,target)
                if q>=m:
                    q-=m
                    continue
                for p,sig in zip(self.positions[j],s):
                    if sig<0:bits+=sum(1<<k for k in p)
                goal=target
                break
            else:raise ValueError("unreachable block index")
        demand(q==0 and goal==(0,0,0))
        self.known[idx]=bits
        return bits


def first_bad(rows):
    demand(all(x.bit_count()==166 for x in rows))
    for s in range(1,SIZE):
        n=sum((v & ((v>>s)|(v<<(SIZE-s)))).bit_count() for v in rows)
        if n!=165:return s,4*n-662
    raise ValueError("valid pair in rejection ledger")


def examine(record,full):
    x,y=record['nine']
    r,s=record['project']
    check(x,y)
    check(r,s)
    groups=[]
    for v,w in ((x,r),(y,s)):
        demand(project(v,3)==project(w,3))
        groups.extend(Block(v,w,t) for t in range(3))
    sizes=[g.count for g in groups]
    demand(sizes==record['blocks'] and min(sizes)>0)
    lines=record['report']
    visited=kept=0
    for side in range(2):
        t=sizes[3*side:3*side+3]
        demand(lines[2*side]=='blocks '+str(side)+' '+' '.join(map(str,t)))
        row=lines[2*side+1] if side==0 else lines[-2]
        tag,h,n,term,m=row.split()
        demand((tag,int(h),int(n),term)==('visit',side,prod(t),'retained') and 0<=int(m)<=int(n))
        visited+=int(n)
        kept+=int(m)
    count=int(lines[-1].split()[1])
    demand(lines[-1]==f'joined {count} accepted 0')
    rejects=lines[3:-2]
    demand(len(rejects)==(count if full else 0))
    seen=set()
    for line in rejects:
        tag,*data=line.split()
        *indices,d,q=map(int,data)
        demand(tag=='reject' and len(indices)==6 and d>8 and tuple(indices) not in seen)
        seen.add(tuple(indices))
        words=[sum(groups[i].negative(indices[i]) for i in range(j,j+3)) for j in (0,3)]
        demand(first_bad(words)==(d,q),"incorrect rejected candidate")
    for g in groups:g.ways.cache_clear()
    return visited,kept,count


def instances():
    return json.loads((E/'sign-lifts.json').read_text())


def verify():
    jobs=instances()
    counts=[]
    for w in ('selected','six'):
        group=jobs.get(w,[])
        if w=='selected':
            demand(len(group)==6)
        else:
            known=[list(map(sequence,t)) for t in json.loads((E/'six.json').read_text())]
            demand([v['project'] for v in group]==known and len(known)==9)
            demand(all(v['nine']==group[0]['nine'] for v in group))
        summaries=[examine(v,w=='six') for v in group]
        counts.append(tuple(map(sum,zip(*summaries))))
        print('sign lift searches',w,len(group),'row choices, retained, joined',*counts[-1])
    demand(counts==[(20125719792,559177,1115),(73331647600,789076,1321)])
    return counts


def replay(state):
    cos=E/'cosines.txt'
    exe=state.compile('full_lifts')
    for name,group in instances().items():
        for j,v in enumerate(group):
            prefix=f'lifts-{name}-{j}'
            data=state.folder/(prefix+'.in')
            values=list(zip(v['nine'],v['project']))
            data.write_text(cos.read_text()+''.join(' '.join(map(str,x))+'\n' for pair in values for x in pair))
            ledger=name=='six'
            cmd=[exe,'--ledger'] if ledger else [exe]
            log=state.job(prefix,cmd,stdin=data)
            actual=log.read_text().splitlines()
            # The order within an equal-key range can depend on std::sort.
            demand(sorted(actual)==sorted(v['report']),prefix)
            examine({**v,'report':actual},ledger)


if __name__=='__main__':
    verify()
