"""Bound ranks five/six by middle-cut directional signatures (safe relaxation)."""
from functools import cache
from itertools import combinations, product
from pathlib import Path
import argparse, json, runpy, subprocess, time
HERE=Path(__file__).resolve().parent
base=runpy.run_path(str(HERE/'rank-five-base.py'))
core,sparse,cross=base['core'],base['sparse'],base['cross']
pairs=base['pairs']; width=base['width']; cap1=base['cap1']; cap2=base['cap2']
joint=base["joint"]
def residual_cap(q,c):return min(252,joint[min(56,c)])
budget_lines=(HERE/'rank-three-budgets.txt').read_text().splitlines()
two_cost=list(map(int,next(x for x in budget_lines if x.startswith('At-most-two-cut budgets:')).split(':',1)[1].split()))
rank3_cost=list(map(int,next(x for x in budget_lines if x.startswith('Rank 3 by stable-pair budgets')).split(':',1)[1].split()))
assert len(two_cost)==len(rank3_cost)==57
def two_bound(c):return min(joint[min(56,c)],two_cost[min(56,c)])
def three_bound(c):return min(joint[min(56,c)],max(252,rank3_cost[min(56,c)]))
CAPS=(width,cap1,two_bound,lambda c:min(252,joint[min(56,c)]),three_bound)

@cache
def signatures(q):
    """All naturally labeled width<=2 posets, then all four removal thresholds.

    Record pair multiplicities, flags for a cut supported exactly on a triple,
    and the surviving-rank cap index for each forced nonempty subset. Index0
    means no cuts; index1 means rank0; index2 rank1; index3 rank2.
    """
    records=set(); possible=list(combinations(range(q),2))
    for edges in range(1<<len(possible)):
        pred=[1<<i for i in range(q)]
        for k,(i,j) in enumerate(possible):
            if edges>>k&1:pred[j]|=1<<i
        if any(pred[j]&pred[i]!=pred[i] for j in range(q) for i in range(q) if pred[j]>>i&1):continue
        if any(all(not(pred[j]>>i&1) for i,j in combinations(A,2)) for A in combinations(range(q),3)):continue
        ideals=[I for I in range(1<<q) if all(not(I>>j&1) or pred[j]&~I==0 for j in range(q))]
        minimal=[j for j in range(q) if pred[j]==1<<j]
        for threshold in product(range(q+1),repeat=4):
            if any(threshold.count(j)<2 for j in minimal):continue
            removed=[sum(1<<u for u,j in enumerate(threshold) if j<q and I>>j&1) for I in ideals if I]
            mult=tuple(removed.count(p) for p in pairs)
            if max(mult,default=0)>2:continue
            flags=sum(1<<i for i in range(4) if (15^(1<<i)) in removed)
            ranks=[]
            for S in range(1,16):
                A=0;missing=False
                for u,j in enumerate(threshold):
                    if S>>u&1:
                        if j==q:missing=True;break
                        A|=pred[j]
                ranks.append(0 if missing else 1+q-A.bit_count())
            records.add((mult,flags,tuple(ranks)))
    return tuple(sorted(records))

@cache
def admissible(q,v):
    allowed=((0,1,2,3),(3,4),(6,))
    return tuple(s for s in signatures(q) if all(x in allowed[m] for x,m in zip(v,s[0])))

@cache
def score(d,v,h_upper,q3_upper,q):
    q2=sum(v);inside,small=core['triple_bounds'](d,v,38)
    loose=[]
    for i in range(4):
        a=[x for m,x in zip(pairs,v) if not m&(1<<i)]
        loose.append(max((row[7] for row in core['six_rows'] if all(x<row[k] for x,k in zip(a,(3,5,6)))),default=0)-1-inside[i])
    best=-1;pidx=list(combinations(range(4),2))
    for _,flags,ranks in admissible(q,v):
        def B(S):return CAPS[ranks[S-1]](d+2*(4-S.bit_count()))
        caps=[loose[i] if flags>>i&1 else small[i] for i in range(4)]
        single=[B(15^(1<<i))-1-inside[i] for i in range(4)]
        double=[B(15^(1<<i)^(1<<j))-3-v[pairs.index(15^(1<<i)^(1<<j))]-inside[i]-inside[j] for i,j in pidx]
        triple=[B(1<<i)-7-sum(x for p,x in zip(pairs,v) if p&(1<<i))-sum(inside[j] for j in range(4) if j!=i) for i in range(4)]
        for h in range(1+q2,min(h_upper,B(15))+1):
            a=[min(x,b-h) for x,b in zip(caps,single)]
            b=[min(a[i]+a[j],x-h) for (i,j),x in zip(pidx,double)]
            t=[x-h for x in triple]
            if min(a+b+t)<0:continue
            z=min(q3_upper,h-1-q2,sum(a),sum(t)//3,*(a[i]+t[i] for i in range(4)),*(b[i]+b[5-i] for i in range(3)))
            best=max(best,h-1+3*q2+z)
    return best


def run(seconds,maxq=4,condition=False, export_tables=None):
    started=time.monotonic();deadline=started+seconds
    ranks=range(2,maxq+1)
    print('signature counts',[(q,len(signatures(q))) for q in ranks],flush=True)
    raw=cross['build']();payload='\n'.join(' '.join(map(str,row)) for row,*_ in raw)
    initial=sparse['initial_bound'];summary_cache={}
    def summaries(q):
        cap=252
        if cap in summary_cache:return summary_cache[cap]
        rows=[[initial(m,min(c,max(0,m*(m-1)-max(0,2*m-8)))) for c in range(49)] for m in range(8)]+[[min(cap,joint[c]) for c in range(49)]]
        data='\n'.join(' '.join(map(str,row)) for row in rows)+'\n'+payload
        out=subprocess.run([HERE/'balanced-four-data.local','38',HERE/'six-exact.txt',HERE/'six-cost-frontiers.txt'],input=data,text=True,capture_output=True,check=True,timeout=max(1,deadline-time.monotonic())).stdout.splitlines()
        result=[{} for _ in range(49)]
        for (_,v,cost,pat),line in zip(raw,out,strict=True):
            nums=list(map(int,line.split()));assert len(nums)==3*(49-cost)
            for c in range(49-cost):result[c+cost].setdefault((v,pat),set()).add((c,*nums[3*c:3*c+3]))
        summary_cache[cap]=result;return result
    restriction=None
    if condition:
        ref=runpy.run_path(str(HERE/'refined-four.py'))
        ref['condition'].__globals__['frontier_path']=HERE/'six-cost-frontiers.txt'
        rows=[[initial(m,min(c,max(0,m*(m-1)-max(0,2*m-8)))) for c in range(49)] for m in range(8)]+[[min(252,joint[c]) for c in range(49)]]
        original_run=subprocess.run
        def bounded_run(*a,**kw):
            kw.setdefault('timeout',max(1,deadline-time.monotonic()))
            return original_run(*a,**kw)
        subprocess.run=bounded_run
        try:restriction=ref['condition'](0,rows)
        finally:subprocess.run=original_run
        print('conditioned per-key callback loaded',flush=True)
    tables={}
    for q in ranks:
        tabs=[{} for _ in range(49)]
        for d in range(4*q,49-4*(3 if q in (2,4) else 2)):
            table={}
            for (v,pat),options in summaries(q)[d].items():
                if time.monotonic()>deadline:print('INCOMPLETE timeout at rank',q,'cost',d,flush=True);return
                bestq=-1
                opts={(min(residual_cap(q,d),other+min(live,residual_cap(q,c))),z) for c,other,live,z in options}
                for h,z in sorted(opts,reverse=True):
                    if z<=bestq:continue
                    bestq=z;val=score(d,base['canonical'](v),h,z,q);base['put'](table,(v,pat),val)
            tabs[d]=base['expand'](table)
            print('built',q,d,'keys',len(tabs[d]),flush=True)
        tables[q]=tabs
    if export_tables is not None:
        export_tables(tables, restriction)
        return
    def join(a,b,qa,qb):
        l=tables[qa][a];r=tables[qb][b];best=0
        lv=[v for v,p in l if not p];rv=[v for v,p in r if not p]
        for v in lv:
            for w in rv:
                if core['room'](v,w)<0:continue
                x=l.get((v,cross['exhausted'](w)));y=r.get((w,cross['exhausted'](v)))
                if x is not None and y is not None:
                    if restriction is not None:
                        x=min(x,restriction[a].get((v,cross['exhausted'](w)),x))
                        y=min(y,restriction[b].get((w,cross['exhausted'](v)),y))
                    best=max(best,16+x+y+sparse['mixed_term'](v,w))
        return best
    comparisons=[(2,3),(3,3)]+([(3,4),(4,4)] if maxq>=4 else [])
    for qa,qb in comparisons:
        best=(0,None)
        for a in range(4*qa,49-4*qb):
            for b in range(4*qb,49-a):
                if time.monotonic()>deadline:print('INCOMPLETE timeout during joins',flush=True);return
                val=join(a,b,qa,qb)
                if val>best[0]:best=(val,(a,b))
        print('COMPLETE rank',qa+qb,'upper',max(252,best[0]),'width-four join',best,flush=True)
    print('seconds',time.monotonic()-started)

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--seconds',type=float,default=900);p.add_argument('--condition',action='store_true');p.add_argument('--max-q',type=int,choices=(3,4),default=4);a=p.parse_args()
    try:run(a.seconds,a.max_q,a.condition)
    except subprocess.TimeoutExpired:print('INCOMPLETE subprocess timeout')
