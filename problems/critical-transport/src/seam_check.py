"""From dyadic seam weights to an obstruction to ANY placement in chordal SLE(8/3).
Only Python integers and the standard library are used in the proof calculation.
"""
import csv,sys,math
from fractions import Fraction as F
from intervals import Box,box,D,floor,ceil,response
from side_layout import targets
def sum_by_size(k):
    v=[r for r in csv.DictReader(open('results/seam.csv')) if int(r['k'])==k]
    assert [int(r['bits']) for r in v]==list(range(1<<(2*k-2)))
    n={int(r['states']) for r in v}
    assert n=={[0,12,512,26324,1503312][k//2]}
    floor_exp=min(int(r['exponent']) for r in v)
    z=[]
    for r in v:
        m=int(r['mantissa']);e=int(r['exponent'])
        assert not m or 2**59<=m<2**60
        z.append(m<<(e-floor_exp))
    assert min(z)>=0
    N=n.pop()
    loss=F((2*N+6)*528+N+1,1<<59)
    assert loss<F(1,10**8)
    return z,1-loss
def analyze(k,z,factor,l,h):
    mass=[0]*4
    for m,r in enumerate(z):mass[((m>>(l-1))&1)+2*((m>>(h-1))&1)]+=r
    def interval(x):
        q=F(x,sum(z))
        return Box(floor(q*factor*D),ceil(q/factor*D))
    p,q,b=interval(mass[1]+mass[3]),interval(mass[2]+mass[3]),interval(mass[3])
    assert 0<p.l<p.h<q.l<q.h<D
    rho=(b-p*q)/(p*q*(1-p)*(1-q)).root()
    x=(p*(1-q)).root();y=(q*(1-p)).root()
    sig=((y-x)/(x+y))**2
    ceiling=response(sig)
    diff=rho-ceiling
    return [p,q,rho,ceiling,diff],[interval(a) for a in mass]
def main():
    if not __debug__:raise RuntimeError('assertions required')
    refs={(int(r['k']),r['pair'],int(r['outcome'])):F(r['polymer']) for r in csv.DictReader(open('results/side_laws.csv')) if r['shift']=='0'}
    out=csv.writer(sys.stdout,lineterminator='\n')
    out.writerow('k j h den'.split()+[item+'_'+side for item in ('p','q','rho','ceiling','gap') for side in ('lo','hi')])
    for k in [2,4,6,8]:
        z,f=sum_by_size(k)
        picks={(l,h):s for s,l,h in targets(k)}
        cert=0
        for l in range(1,2*k-2):
            for h in range(l+1,2*k-1):
                vs,law=analyze(k,z,f,l,h)
                out.writerow([k,l,h,D,*[x for u in vs for x in u.data()]])
                cert+=vs[-1].l>0
                if (l,h) in picks:
                    if k>2:
                        # Only a consistency check on the independently obtained positive answers.
                        for t,a in enumerate(law):
                            assert a.l<=D*refs[k,picks[l,h],t]<=a.h
                        if picks[l,h]=='primary':assert vs[-1].l>2*D//10000
                    print(k,picks[l,h],'gap',vs[-1].l/D,vs[-1].h/D,file=sys.stderr)
        print(k,'positive lower bounds',cert,'of',math.comb(2*k-2,2),file=sys.stderr)
if __name__=='__main__':main()
