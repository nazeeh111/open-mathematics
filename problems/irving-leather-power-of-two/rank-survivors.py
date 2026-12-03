"""Exact surviving-cut filters in directional rank signatures."""
from pathlib import Path
from functools import cache
from itertools import combinations,product
import argparse,json,runpy,time,subprocess,hashlib
HERE=Path(__file__).resolve().parent
frozen=runpy.run_path(str(HERE/'rank-survivors-base.py'))
core,sparse,cross,base=frozen['core'],frozen['sparse'],frozen['cross'],frozen['base']
pairs=frozen['pairs'];joint=frozen['joint'];width=frozen['width'];unique=frozen['cap1']
source=(HERE/'rank-three-exact.txt').read_text().splitlines()
two=list(map(int,next(x for x in source if x.startswith('At-most-two-cut budgets:')).split(':',1)[1].split()))
rank3=list(map(int,next(x for x in source if x.startswith('Rank 3 by stable-pair budgets')).split(':',1)[1].split()))
assert len(two)==len(rank3)==57
CAP=None

@cache
def signatures(q):
    result=set();rel=list(combinations(range(q),2))
    for bits in range(1<<len(rel)):
        pred=[1<<j for j in range(q)]
        for k,(i,j) in enumerate(rel):
            if bits>>k&1:pred[j]|=1<<i
        if any(pred[j]&pred[i]!=pred[i] for j in range(q) for i in range(q) if pred[j]>>i&1):continue
        if any(all(not(pred[j]>>i&1) for i,j in combinations(A,2)) for A in combinations(range(q),3)):continue
        ideals=[I for I in range(1<<q) if all(not(I>>j&1) or pred[j]&~I==0 for j in range(q))]
        minimal=[j for j in range(q) if pred[j]==1<<j]
        for threshold in product(range(q+1),repeat=4):
            if any(threshold.count(j)<2 for j in minimal):continue
            def K(I):return sum(1<<u for u,j in enumerate(threshold) if j<q and I>>j&1)
            removed=[K(I) for I in ideals if I]
            mult=tuple(removed.count(p) for p in pairs)
            if max(mult)>2:continue
            flags=sum(1<<i for i in range(4) if (15^(1<<i)) in removed)
            survivors=[]
            for S in range(1,16):
                A=0;missing=False
                for u,j in enumerate(threshold):
                    if S>>u&1:
                        if j==q:missing=True;break
                        A|=pred[j]
                survivors.append((-1,0,0) if missing else (q-A.bit_count(),K(A),K((1<<q)-1)))
            result.add((mult,flags,tuple(survivors)))
    return tuple(sorted(result))

@cache
def admissible(q,v):
    allowed=((0,1,2,3),(3,4),(6,))
    return tuple(s for s in signatures(q) if all(x in allowed[m] for x,m in zip(v,s[0])))

@cache
def survivor_bound(t,K0,K1,S,c):
    if t<0:return width(c)
    h=2*(K0.bit_count()-S.bit_count())
    assert 0<=h<=8 and not(S&~K0) and not(K0&~K1)
    # Earliest head, t advances (at least4 each), and the final four swaps.
    if c<h+4*t+8:return 0
    if t==0:value=min(CAP['exact_one'][h][c],unique(c))
    elif t==1:
        lo=max(2,K1.bit_count()-K0.bit_count());hi=K1.bit_count()
        value=max((CAP['exact_two'][str(k)][h][c] for k in range(lo,hi+1)),default=0)
        value=min(value,two[c])
    elif t==2:value=min(CAP['rank_two'][c],252)
    elif t==3:value=rank3[c]
    else:raise ValueError(t)
    return min(value,joint[c])

@cache
def score(d,v,h_upper,q3_upper,q):
    q2=sum(v);inside,small=core['triple_bounds'](d,v,38)
    loose=[]
    for i in range(4):
        a=[x for m,x in zip(pairs,v) if not m&(1<<i)]
        loose.append(max((row[7] for row in core['six_rows'] if all(x<row[k] for x,k in zip(a,(3,5,6)))),default=0)-1-inside[i])
    best=-1;ij=list(combinations(range(4),2))
    for _,flags,survivors in admissible(q,v):
        def B(S):return survivor_bound(*survivors[S-1],S,d+2*(4-S.bit_count()))
        caps=[loose[i] if flags>>i&1 else small[i] for i in range(4)]
        singles=[B(15^(1<<i))-1-inside[i] for i in range(4)]
        doubles=[B(15^(1<<i)^(1<<j))-3-v[pairs.index(15^(1<<i)^(1<<j))]-inside[i]-inside[j] for i,j in ij]
        triples=[B(1<<i)-7-sum(x for p,x in zip(pairs,v) if p&(1<<i))-sum(inside[j] for j in range(4) if j!=i) for i in range(4)]
        for h in range(1+q2,min(h_upper,B(15))+1):
            a=[min(cap,x-h) for cap,x in zip(caps,singles)]
            b=[min(a[i]+a[j],x-h) for (i,j),x in zip(ij,doubles)]
            t=[x-h for x in triples]
            if min(a+b+t)<0:continue
            z=min(q3_upper,h-1-q2,sum(a),sum(t)//3,*(a[i]+t[i] for i in range(4)),*(b[i]+b[5-i] for i in range(3)))
            best=max(best,h-1+3*q2+z)
    return best


def run(seconds,path,grid_filter=False,cache_path=None,resume_cache=None):
    global CAP
    started=time.monotonic();deadline=started+seconds
    CAP=json.loads(Path(path).read_text())
    assert len(CAP['exact_one'])>=9 and all(len(x)==57 for x in CAP['exact_one'][:9])
    assert all(len(CAP['exact_two'][str(k)])>=9 for k in (2,3,4)) and len(CAP['rank_two'])==57
    print('survivor-caps sha256',hashlib.sha256(Path(path).read_bytes()).hexdigest(),flush=True)
    print('exact survivor signatures',[(q,len(signatures(q))) for q in (2,3,4)],flush=True)
    # Keep the inherited at-most caps for arbitrary live-prefix submarkets.
    # Only the forced-subset side inequalities are replaced by exact filters.
    g=frozen['run'].__globals__;g['signatures']=signatures;g['score']=score
    cache_inputs={str(p):hashlib.sha256(p.read_bytes()).hexdigest() for p in [HERE/'rank-survivors.py',HERE/'rank-survivors-base.py',HERE/'survivor-caps.json',HERE/'rank-three-exact.txt',HERE/'rank-five-base.py',HERE/'joint-cut.txt',HERE/'unique-cut.txt',HERE/'balanced-four.py',HERE/'cross-cells.py',HERE/'sparse-upper.py',HERE/'missing-factor.py',HERE/'paired-resources.py',HERE/'balanced-four-width.py',HERE/'six-exact.txt',HERE/'six-cost-frontiers.txt',HERE/'refined-four.py',HERE/'balanced-four-data.cpp',HERE/'balanced-four-data.local',HERE/'sparse-budget.cpp',HERE/'missing-budget-first.local']}
    def finish(tables,restriction):
        if cache_path is not None:
            def encode(table):return [[list(v),pat,score] for (v,pat),score in table.items()]
            payload={'inputs':cache_inputs,'tables':{str(q):[encode(t) for t in ts] for q,ts in tables.items()},'restriction':[encode(t) for t in restriction]}
            Path(cache_path).write_text(json.dumps(payload,separators=(',',':')))
            print('tables checkpoint',str(cache_path),flush=True)
        print('canonical-middle grid filter',grid_filter,flush=True)
        def join(qa,qb,a,b):
            l=tables[qa][a];rr=tables[qb][b];best=0;witness=None
            for v,p in l:
                if p:continue
                for w,t in rr:
                    if t or core['room'](v,w)<0:continue
                    # A rank-preserving representative exists without this
                    # violation. This is used only inside the all-splits max.
                    if grid_filter and any((v[i]==6 and w[j]>=4) or (w[i]==6 and v[j]>=4) for i,j in enumerate(sparse['COMPLEMENT'])):continue
                    x=l.get((v,cross['exhausted'](w)));y=rr.get((w,cross['exhausted'](v)))
                    if x is None or y is None:continue
                    x=min(x,restriction[a].get((v,cross['exhausted'](w)),x));y=min(y,restriction[b].get((w,cross['exhausted'](v)),y))
                    z=16+x+y+sparse['mixed_term'](v,w)
                    if z>best:best=z;witness=(a,b,v,w)
            return best,witness
        for qa,qb in ((2,3),(3,3),(3,4),(4,4)):
            values=[0]*57;best=(0,None)
            for a in range(4*qa,49-4*qb):
                for b in range(4*qb,49-a):
                    if time.monotonic()>deadline:print('INCOMPLETE joins',qa+qb,flush=True);return
                    z,w=join(qa,qb,a,b);values[8+a+b]=max(values[8+a+b],z)
                    if z>best[0]:best=(z,w)
            for c in range(1,57):values[c]=max(values[c],values[c-1])
            print('COMPLETE exact rank',qa+qb,'upper',best,'seconds',time.monotonic()-started,flush=True)
            print('Rank',qa+qb,'by stable-pair budgets 8 through 64:',*values,flush=True)
        print('COMPLETE seconds',time.monotonic()-started,flush=True)
    if resume_cache is not None:
        payload=json.loads(Path(resume_cache).read_text());assert payload['inputs']==cache_inputs,'cache inputs changed'
        def decode(rows):return {(tuple(v),pat):score for v,pat,score in rows}
        finish({int(q):[decode(t) for t in ts] for q,ts in payload['tables'].items()},[decode(t) for t in payload['restriction']])
    else:frozen['run'](seconds,maxq=4,condition=True,export_tables=finish)

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--seconds',type=float,default=900);p.add_argument('--caps',default=str(HERE/'survivor-caps.json'));p.add_argument('--grid-filter',action='store_true');p.add_argument('--cache');p.add_argument('--resume-cache');a=p.parse_args()
    try:run(a.seconds,a.caps,a.grid_filter,a.cache,a.resume_cache)
    except subprocess.TimeoutExpired:print('INCOMPLETE subprocess timeout')
