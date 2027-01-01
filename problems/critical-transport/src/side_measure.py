"""Measure visit words with each pair of side bits. Contains an independent path enumeration."""
from side_layout import shifts,sizes,targets
from word_layout import geometry,bands
from word_measure import words_job
from pathlib import Path
import csv,hashlib,math,sys,subprocess,json
def pin():
    p=Path('results/sides.sha256')
    if p.is_file():
        for s in p.read_text().splitlines():
            sig,name=s.split(None,1)
            assert hashlib.sha256(Path(name).read_bytes()).hexdigest()==sig
    else:
        val=json.loads(Path('log/side_forecasts.json').read_text())['output']['side_forecasts.csv']
        assert hashlib.sha256(Path('results/side_forecasts.csv').read_bytes()).hexdigest()==val
def brute(j):
    k=2
    g,a,b=geometry(k,j,0);regions=bands(k);cells=list(g)
    number={p:i for i,p in enumerate(cells)}
    probes=[2,4]
    edges=[]
    for x,y in cells:
        edges.append([(number[(u,v)],sum(1<<t for t,f in enumerate(probes) if x==u and x<f and min(y,v)==2*k-1)) for u,v in g[x,y]])
    hits=[0 if p not in regions else 1<<regions[p] for p in cells]
    count=[[0]*len(cells) for _ in range(1024)];finish=number[b]
    def walk(i,seen,hit,side,length):
        hit|=hits[i]
        if i==finish:
            count[256*side+hit][length]+=1
            return
        seen|=1<<i
        for v,f in edges[i]:
            if not (seen>>v&1):walk(v,seen,hit,side^f,length+1)
    walk(number[a],0,0,0,0)
    assert sum(map(sum,count))==[68096,62656,68096][j+1]
    x=1/math.sqrt(2+math.sqrt(2))
    return [math.fsum(n*x**i for i,n in enumerate(a)) for a in count]
def measure(k):
    parms=[str(x) for name,l,h in targets(k) for x in (l,h)]
    data=subprocess.check_output(['build/words',*parms],input=words_job(k),text=True).splitlines()
    base={(int(r['shift']),int(r['mask'])):float(r['mass']) for r in csv.DictReader(open('results/words.csv')) if int(r['k'])==k}
    for j,line in zip(shifts,data,strict=True):
        a,b,*v=map(float,line.split())
        assert (a,b)==(k,2*k-1+2*j) and len(v)==1024*len(targets(k)) and min(v)>=0
        if k==2:
            truth=brute(j)
            assert all(math.isclose(x,y,rel_tol=1e-11) for x,y in zip(truth,v,strict=True))
            print('tiny direct check',j,file=sys.stderr,flush=True)
        for ix,(s,l,h) in enumerate(targets(k)):
            q=v[ix*1024:(ix+1)*1024]
            z=math.fsum(q)
            assert all(not any(q[i::256]) for i in range(256) if not base[j,i])
            diff=max(abs(math.fsum(q[i::256])/base[j,i]-1) for i in range(256) if base[j,i])
            assert diff<1e-11,(k,j,s,diff)
            print('visit marginal',k,j,s,diff,file=sys.stderr,flush=True)
            for i in range(256):yield [k,j,s,i,*[x/z for x in q[i::256]]]
def main(selected):
    pin()
    out=csv.writer(sys.stdout,lineterminator='\n')
    out.writerow('k shift pair mask hit0 hit1 hit2 hit3'.split())
    for k in selected:
        for row in measure(k):
            if k!=2:out.writerow(row)
        sys.stdout.flush()
if __name__=='__main__':main(tuple(map(int,sys.argv[1:])) or sizes)
