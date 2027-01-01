"""A gallery of example paths. Selection by topology is solely for illustration."""
from side_layout import shifts,sizes,targets
from word_layout import request,geometry
from field import decode
import json,subprocess,sys
def side(p,k,a):
    return sum(x%(4*k-1)<2*a and {x//(4*k-1),y//(4*k-1)}=={2*k-1,2*k} for x,y in zip(p,p[1:]))%2
def event(p,k,l,h):return side(p,k,l)+2*side(p,k,h)
def make(k,shift,draws):
    g,a,b=geometry(k,shift,0)
    job=request(k,shift,0).split();job[7]=str(draws)
    data=subprocess.check_output(['build/field'],input=' '.join(job)+'\n',text=True).splitlines()
    assert len(data)==draws+1
    sample=[decode(d,g,a,b,4*k-1) for d in data[1:]]
    for s,l,h in targets(k):
        hits=[[] for j in range(4)]
        for i,p in enumerate(sample):hits[event(p,k,l,h)].append(i)
        for t,sel in enumerate(hits):
            # Use the first matching example. No simulated frequencies are used in a score.
            i=sel[0] if sel else None
            yield dict(k=k,shift=shift,pair=s,code=t,index=i,path=sample[i] if i is not None else [])
        print('illustrations',k,shift,s,[int(bool(v)) for v in hits],file=sys.stderr,flush=True)
def main():
    print(json.dumps([a for k in sizes[1:] for j in shifts for a in make(k,j,1024)],separators=(',',':')))
if __name__=='__main__':main()
