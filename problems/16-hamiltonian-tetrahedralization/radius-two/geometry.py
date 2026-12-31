"""Independent tetrahedral mesh witnesses for the four-spoke and flat cases."""
from itertools import combinations
from pathlib import Path
from fractions import Fraction as F
from collections import Counter
import subprocess,sys
auditor = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).resolve().parents[1] / 'cactus-meshes'
sys.path.insert(0, str(auditor.resolve()))
from audit import Audit


def check(q,walk,start,end):
    path=[tuple(sorted(t))for t in walk]
    shell=q.mesh(path,path=True)
    for t,f in ((path[0],start),(path[-1],end)):
        assert set(f)<=set(t) and tuple(sorted(f)) in shell


def family(yp,z,lower):
    # d projects below the diagonal when yp<0.  Its opposite spoke
    # then joins d to j, with a support hit exactly when z=1.
    def h(a,b,c):
        from math import lcm
        D=lcm(F(a).denominator,F(b).denominator,F(c).denominator)
        return tuple(int(D*x) for x in (a,b,c,1))
    return dict(g=h(0,0,0),i=h(-2,0,1),k=h(2,0,1),j=h(0,2,1),
                l=h(0,-2,lower),d=h(0,yp,z))


def local(t,u,v):
    P=family(t,u,v)
    if t>0:
        # Reflect the two tips for using the templates with a positive hit.
        P['l'],P['j']=P['j'],P['l']
    q=Audit(P)
    ports=['gij','gjk','gkl','gil']
    old=['gdij','gdjk','gdkl','gdil']
    for i in range(4):
        seq=(old[i:]+old[:i])
        check(q,seq,ports[i],ports[i-1])
    # Two complementary pairings cover the unchanged cycle.
    for rot in (0,1):
        z=old[rot:]+old[:rot]
        assert all(len(set(a)&set(b))==3 for a,b in ((z[0],z[1]),(z[2],z[3])))
    if not t:
        seq=['gijk','dijk','dikl','gikl']
        for i in [0,1]:
            check(q,seq,ports[i],ports[i+2])
    else:
        new=['gijk']+(['dijk'] if u!=1 else [])+['gdik']
        for i in [0,1]:
            seq=new+([old[3],old[2]]if i==0 else [old[2],old[3]])
            check(q,seq,ports[i],ports[i+2])
            # A nonexposed new face opposite g at the entered port is used.
            if u==1:assert frozenset('ijkd')in q.facets
            else:assert set(new[0])&set(new[1])==set('ijk')
    return q.pairs


def examples():
    lines=subprocess.check_output([sys.executable,'-B',str(Path(__file__).with_name('wheel.py')),'--orders'],
                                  text=True).splitlines()
    n=0;m=0;c=0
    for line in lines:
        if not line.startswith(('11 ','15 ')):continue
        size,side,mode,*data=line.split()
        a=int(size)
        left=next(i for i,t in enumerate(data) if t in ('marks','cycle'))
        start,finish=data[left+1],data[-1]
        order=data[left+2:-1]
        assert all(len(w)==4 for w in order),line
        P=dict(p=(1,0,0,1),a=(0,1,0,1),c=(0,0,1,1),t=(0,0,-1,1),
               q=(-1,0,0,1),v=(a,-2,0,20),g=(1,1,1,2),
               b=(2,7,1,8) if mode=='aligned'else (18,27,5,40),
               r=(9,30,10,39),y=(30,9,10,39))
        if side=='mirror':P.update(q=(-2,a,0,20),v=(0,-1,0,1))
        q=Audit(P)
        assert min(q.deg.values())>=4
        assert [x for x in q.facets if len(x)>3]==[set('pbat')]
        check(q,order,start,finish)
        c+=q.pairs
        n+=1
        m+=len(order)
    assert n==32 and m==416
    print('Audited published hulls',n,'paths',m,'cells',c,'pair tests')


if __name__=='__main__':
    assert __debug__
    total=local(0,2,1)
    for n in (1,2,5,12,200,500):
        eps=F(1,2**n)
        total+=local(eps,2,1)+local(-eps,2,1)
        total+=local(-1,1+eps,F(1,2))+local(-1,1,F(1,2))
    print('Local wheels: 25 runs x 6 marked pairs, both two-path covers; pair tests',total)
    examples()
