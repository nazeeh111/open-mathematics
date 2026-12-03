"""Two oriented middle cuts for exact odd full-cut ranks five and seven."""
from pathlib import Path
from functools import cache
from collections import Counter
from types import FunctionType
import argparse,runpy,subprocess,time
HERE=Path(__file__).resolve().parent
r=runpy.run_path(str(HERE/'rank-five.py'))
core,sparse,cross,base=r['core'],r['sparse'],r['cross'],r['base']
joint=r['joint']
exact=(HERE/'rank-three-exact.txt').read_text().splitlines()
rank3=list(map(int,next(s for s in exact if s.startswith('Rank 3 by stable-pair budgets')).split(':',1)[1].split()))
two=list(map(int,next(s for s in exact if s.startswith('At-most-two-cut budgets:')).split(':',1)[1].split()))
assert len(rank3)==len(two)==57
caps=(r['width'],r['cap1'],lambda c:min(joint[min(c,56)],two[min(c,56)]),lambda c:min(252,joint[min(c,56)]),lambda c:min(joint[min(c,56)],max(252,rank3[min(c,56)])))
def category(sig):return 2 if any(sig[0]) else 3 if sig[1] else 4
# Own function globals and cache: never edit frozen rank-five modules.
functions={}
for group in (0,2,3,4):
    g=r['score'].__wrapped__.__globals__.copy();g['CAPS']=caps
    g['admissible']=(lambda q,v,group=group:tuple(s for s in r['admissible'](q,v) if not group or category(s)==group))
    functions[group]=cache(FunctionType(r['score'].__wrapped__.__code__,g))


def run(seconds):
    start=time.monotonic();deadline=start+seconds
    print('Signature categories',[(q,dict(Counter(category(s) for s in r['signatures'](q)))) for q in (2,3,4)],flush=True)
    raw=cross['build']();payload='\n'.join(' '.join(map(str,row)) for row,*_ in raw)
    initial=sparse['initial_bound']
    rows=[[initial(m,min(c,max(0,m*(m-1)-max(0,2*m-8)))) for c in range(49)] for m in range(8)]+[[min(252,joint[c]) for c in range(49)]]
    ref=runpy.run_path(str(HERE/'refined-four.py'));ref['condition'].__globals__['frontier_path']=HERE/'six-cost-frontiers.txt'
    original=subprocess.run
    def bounded(*args,**kw):kw.setdefault('timeout',max(1,deadline-time.monotonic()));return original(*args,**kw)
    subprocess.run=bounded
    try:restriction=ref['condition'](0,rows)
    finally:subprocess.run=original
    print('Per-key exact-cost conditioning loaded',flush=True)
    data='\n'.join(' '.join(map(str,row)) for row in rows)+'\n'+payload
    lines=subprocess.run([HERE/'balanced-four-data.local','38',HERE/'six-exact.txt',HERE/'six-cost-frontiers.txt'],input=data,text=True,check=True,capture_output=True,timeout=max(1,deadline-time.monotonic())).stdout.splitlines()
    summaries=[{} for _ in range(49)]
    for (_,v,cost,p),line in zip(raw,lines,strict=True):
        nums=list(map(int,line.split()));assert len(nums)==3*(49-cost)
        for c in range(49-cost):summaries[c+cost].setdefault((v,p),set()).add((c,*nums[3*c:3*c+3]))
    tables={}
    for q in (2,3,4):
        groups=(0,) if q==2 else (2,3,4)
        for k in groups:tables[q,k]=[{} for _ in range(49)]
        for d in range(4*q,49-4*(3 if q in (2,4) else 2)):
            out={k:{} for k in groups}
            for (v,p),opts in summaries[d].items():
                if time.monotonic()>deadline:print('INCOMPLETE tables',q,d,flush=True);return
                bestq=-1
                states=sorted({(min(252,joint[d],other+min(live,252,joint[c])),z) for c,other,live,z in opts},reverse=True)
                for h,z in states:
                    if z<=bestq:continue
                    bestq=z
                    for k in groups:base['put'](out[k],(v,p),functions[k](d,base['canonical'](v),h,z,q))
            for k in groups:tables[q,k][d]=base['expand'](out[k])
            print('built',q,d,flush=True)
        if q==3:
            tables[3,0]=[{key:max(tables[3,k][d].get(key,-1) for k in groups) for key in set().union(*(tables[3,k][d] for k in groups))} for d in range(49)]
    @cache
    def U(q,k,a,b):
        l=tables[q,0][a];rr=tables[q+1,k][b];best=0
        for v,p in l:
            if p:continue
            for w,t in rr:
                if t or core['room'](v,w)<0:continue
                x=l.get((v,cross['exhausted'](w)));y=rr.get((w,cross['exhausted'](v)))
                if x is None or y is None:continue
                x=min(x,restriction[a].get((v,cross['exhausted'](w)),x));y=min(y,restriction[b].get((w,cross['exhausted'](v)),y))
                best=max(best,16+x+y+sparse['mixed_term'](v,w))
        return best
    shifts={2:(4,8),3:(6,*range(8,25)),4:(8,*range(10,49))}
    for q in (2,3):
        best=(0,None)
        for k,ds in shifts.items():
            local=(0,None)
            for a in range(4*q,49-4*(q+1)):
                for b in range(4*(q+1),49-a):
                    for delta in ds:
                        if b-delta<4*q or a+delta<4*(q+1):continue
                        if time.monotonic()>deadline:print('INCOMPLETE joins rank',2*q+1,flush=True);return
                        val=min(U(q,k,a,b),U(q,k,b-delta,a+delta))
                        if val>local[0]:local=(val,(a,b,delta))
            print('COMPLETE category',2*q+1,k,local,flush=True)
            if local[0]>best[0]:best=local
        print('COMPLETE odd rank',2*q+1,'upper',max(252,best[0]),'join',best,flush=True)
    print('seconds',time.monotonic()-start,flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--seconds',type=float,default=900);a=p.parse_args()
    try:run(a.seconds)
    except subprocess.TimeoutExpired:print('INCOMPLETE subprocess timeout')
