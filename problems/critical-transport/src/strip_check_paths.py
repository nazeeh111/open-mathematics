"""Independent check by DFS of entire paths in short finite strip rectangles."""
import math,csv,sys,subprocess,io
from collections import Counter

def enumerate_paths(h,l,t):
    end=(t,h-1)
    count=Counter()
    start=(0,0)
    seen={start}
    def find(v):
        if v==end:
            count[len(seen)]+=1
            return
        a,b=v
        for p,q in ((a-1,b),(a+1,b),(a,b+1 if (a-b)%2 else b-1)):
            w=p,q
            if -2*l<=p<=t+2*l and 0<=q<h and w not in seen:
                seen.add(w);find(w);seen.remove(w)
    find(start)
    return count

def main():
    if not __debug__:raise RuntimeError('checks need assertions')
    x=(2+math.sqrt(2))**-.5
    empty=total=n=0;err=0.
    for left,hmax,width in ((0,6,4),(1,5,3),(2,4,2)):
        c=subprocess.check_output(['build/bridge_strip','1',str(hmax),str(left),str(width)],text=True)
        for r in csv.DictReader(io.StringIO(c)):
            h,l,t=[int(r[z]) for z in ['rows','left','t']]
            assert l==left
            paths=enumerate_paths(h,l,t)
            if not paths:
                assert float(r["value"])==0.
                empty+=1;n+=1;continue
            total+=sum(paths.values());n+=1
            b=math.fsum(x**k*v for k,v in paths.items())
            err=max(err,abs(float(r['value'])/b-1))
    print('Matched',n,'finite rectangles,',total,'paths,',empty,'zero masses, maximum relative discrepancy',err)
    assert err<2e-13
if __name__=='__main__':main()
