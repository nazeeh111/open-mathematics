"""Direct positive joint word calculation and comparisons with subset deletions."""
from word_layout import sizes,shifts,bands,geometry,request,avoid
import math,sys,csv,subprocess
from pathlib import Path
import hashlib
def check_pin():
    p=Path('results/words.sha256')
    if p.exists():
        for line in p.read_text().splitlines():
            sig,x=line.split(None,1)
            assert hashlib.sha256(Path(x).read_bytes()).hexdigest()==sig
    else:
        # The replay driver seals its own previously generated forecasts under log/.
        import json
        pin=json.load(open('log/word_forecasts.json'))['output']['word_forecasts.csv']
        assert hashlib.sha256(Path('results/word_forecasts.csv').read_bytes()).hexdigest()==pin

def words_job(k):
    a=2*k-1
    C=bands(k)
    return ' '.join(map(str,[k,a,len(shifts),*[a+2*j for j in shifts],*[C.get((x,y),-1) for y in range(4*k) for x in range(4*k-1)]]))+'\n'
def brute(k,j):
    g,a,b=geometry(k,j,0);c=bands(k)
    idx={v:i for i,v in enumerate(g)}
    on=[1<<c[v] if v in c else 0 for v in g]
    links=[[idx[w] for w in g[v]] for v in g]
    targets=idx[b];total=[[0]*len(g) for _ in range(256)]
    def visit(v,mask,word,steps):
        word|=on[v]
        if v==targets:
            total[word][steps]+=1
            return
        mask|=1<<v
        for u in links[v]:
            if not (mask>>u&1):visit(u,mask,word,steps+1)
    visit(idx[a],0,0,0)
    x=1/math.sqrt(2+math.sqrt(2))
    return [math.fsum(n*x**j for j,n in enumerate(row)) for row in total],sum(sum(r) for r in total)
def main(sizes):
    check_pin()
    out=csv.writer(sys.stdout,lineterminator='\n')
    out.writerow('k shift mask mass probability avoid'.split())
    for k in sizes:
        lines=subprocess.check_output(['build/words'],input=words_job(k),text=True).splitlines()
        for j,line in zip(shifts,lines,strict=True):
            a,b,*mass=map(float,line.split())
            assert a==k and b==2*k-1+2*j and len(mass)==256 and min(mass)>=0
            Z=math.fsum(mass)
            assert Z>0
            law=[r/Z for r in mass];vals=avoid(law)
            if k==2:
                direct,num=brute(k,j)
                assert all(math.isclose(x,y,rel_tol=5e-12) for x,y in zip(mass,direct))
                print(k,j,'enumerated',num,'paths',file=sys.stderr)
            tests=(range(256) if k<=4 else (0,1,37,85,127,193,225,254,255) if k==6 else (0,63,170,255))
            alt=subprocess.check_output(['build/frontier'],input=''.join(request(k,j,a)+'\n' for a in tests),text=True).splitlines()
            err=max(abs(float(s.split()[0])/(Z*vals[mask])-1) for mask,s in zip(tests,alt,strict=True))
            assert err<3e-11,(k,j,err)
            print(k,j,len(tests),'avoidance check max relative error',err,file=sys.stderr)
            for i in range(256):out.writerow([k,j,i,mass[i],law[i],vals[i]])
            sys.stdout.flush()
if __name__=='__main__':main(tuple(map(int,sys.argv[1:])) or sizes)
