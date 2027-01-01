"""Evaluate the frozen prediction with integers. Check the separate path transfer."""
from fractions import Fraction as F
from pathlib import Path
import csv,sys,hashlib
from intervals import D,box,Box,pi,ceil,floor
from strip_bounds import enclose_raw
from arch_poly import fmt

def amplitude():
    # Gamma(3/4) = 4 integral t^2 exp(-t^4) dt. Integrate to t=3.
    # Two Taylor polynomials bracket the integrand at every nonnegative argument.
    term=F(1)
    a=F(0)
    for j in range(401):
        a+=108*term/(4*j+3)
        if j==399:lo=a
        term*=-F(81,j+1)
    hi=a+F(1,3)*F(3,8)**81
    assert hi>lo and hi-lo<F(1,10**32)
    gamma=Box(floor(lo*D),ceil(hi*D))
    return (box(2).root()-1)*gamma*(box(32)/(3*box(3).root())).root(4)/pi.root()

def read(file):
    with open(file) as stream:return list(csv.DictReader(stream))
def convert(i):return F(i,D)
def interval(lo,hi):
    a,b=F(lo),F(hi)
    assert a>0 and a<=b
    return Box(floor(a*D),ceil(b*D))
def precision():
    if Path("results/arch.sha256").is_file():
        for row in Path("results/arch.sha256").read_text().splitlines():
            h,p=row.split(None,1)
            assert hashlib.sha256(Path(p).read_bytes()).hexdigest()==h
def report(polys,paths,bridges):
    M={int(v["rows"]):interval(v["lo"],v["hi"]) for v in polys}
    assert all(0<val.h-val.l<=10**4 for val in M.values())
    assert list(M)==[*range(1,18),32,64,128,256]
    c=(2-box(2).root()).root()/2
    a=amplitude()
    print('Leading constant between',fmt(convert(a.l),False),fmt(convert(a.h),True),file=sys.stderr)
    assert len(paths)==12
    for j,v in enumerate(paths,1):
        assert int(v['rows'])==j
        z=dict(v,sum=v['return_mass'],m2=v['moment'],m4=v['moment'])
        centers,radii=enclose_raw(z)
        assert centers[1]-radii[1]<convert(M[j].l)<=convert(M[j].h)<centers[1]+radii[1]
        ret=interval(centers[0]-radii[0],centers[0]+radii[0])
        spin=1-2*c*ret
        b=bridges[j-1]
        assert int(b['rows'])==j
        bridge=interval(b['B_lo'],b['B_hi'])
        assert max(bridge.l,spin.l)<=min(bridge.h,spin.h)
    print('12 direct arch transfers enclose the polynomial values and agree with bridge flux',file=sys.stderr)
    def show(v):
        if v is None:return ['','']
        return [fmt(convert(v.l),False,14),fmt(convert(v.h),True,14)]
    def scale(h):return box(h**3).root(4)
    def error(v):
        r=v/a
        if r.l<=D<=r.h:return Box(0,max(r.h-D,D-r.l))
        return r-1 if r.l>D else 1-r
    def err(v):
        if v is None:return ['','']
        return show(error(v))
    out=csv.writer(sys.stdout,lineterminator='\n')
    out.writerow(['rows']+[k+s for k in ['raw_ratio','raw_relative_error','difference','difference_relative_error','step_over_bridge'] for s in ['_lo','_hi']])
    for n,m in M.items():
        u=m/scale(n)
        d=(m-M[n//2])/(scale(n)-scale(n//2)) if n%2==0 and n//2 in M else None
        step=None
        if n<=16:
            r=bridges[n-1]
            step=(M[n+1]-m)/interval(r['B_lo'],r['B_hi'])
        out.writerow([n]+show(u)+err(u)+show(d)+err(d)+show(step))
        if n==256:
            for name,q,t in [('raw',u,2*D//100),('difference',d,D//200)]:
                z=error(q)
                print(name,'relative error',show(z),'pass' if z.h<t else 'miss' if z.l>=t else 'unresolved',file=sys.stderr)
def main():
    if not __debug__:raise RuntimeError('run without optimization')
    precision()
    files=sys.argv[1:] or ['results/arch_moments.csv','results/arch_paths.csv','results/strip_bounds.csv']
    report(*map(read,files))
if __name__=='__main__':main()
