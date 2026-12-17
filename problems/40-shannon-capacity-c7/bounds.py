"""Exact decimal enclosures, with no floating point or transcendental library."""
import json
from verify import DATA, read, check
from renewal import bracket


def lower_grid(negative,left,right):
    check(negative(left) and not negative(right),'unbracketed')
    while right-left>1:
        mid=(left+right)//2
        if negative(mid):
            left=mid
        else:
            right=mid
    return left


def calculate(places=36):
    scale=10**places
    def theta_poly(n):
        # x^3+7x^2-49x+49 increases on [3, 7/2]. Its unique zero
        # there is theta(C7), obtained by c=x/(7-x) in the cosine cubic.
        return ((n+7*scale)*n-49*scale**2)*n+49*scale**3
    def codefloor(v):
        m,d=int(v['M']),v['dimension']
        bound=m*scale**d
        a=lower_grid(lambda x:x**d<bound,3*scale,7*scale//2)
        check(a**d<bound<(a+1)**d,'grid endpoint')
        return a
    def grid(n):
        return f'{n//scale}.{n%scale:0{places}d}'
    def interval(n,h=1):
        return [grid(n),grid(n+h)]
    report,competitor=map(lambda name:read(DATA/name),('verified.json','comparison.json'))
    first=read(DATA/'first.json')
    extra={k:read(DATA/path) for k,path in (
        ('du','du.json'),('published','preceding.json'),('earlier','earlier.json.gz'),
        ('placement','placement.json.gz'),('initial39','initial39.json.gz'))}
    extra.update(read(DATA/'wright.json'))
    a=codefloor(report)
    comparisons={}
    for name,r in extra.items():
        x=codefloor(r)
        check(a>x+1 and int(report['M'])**r['dimension'] > int(r['M'])**report['dimension'], name)
        comparisons[name]={'rate':interval(x),'gain':interval(a-x-1,2)}
    b=codefloor(competitor)
    c=codefloor(first)
    t=lower_grid(lambda n:theta_poly(n)<0,3*scale,7*scale//2)
    check(theta_poly(t)<0<theta_poly(t+1),'theta interval')
    check(b+1<c and c+1<a<t-1,'ordering')
    m,d=int(report['M']),report['dimension']
    k,e=int(competitor['M']),competitor['dimension']
    check(m**e>k**d,'cross powers')
    f,r=int(first['M']),first['dimension']
    check(m**r>f**d and f**e>k**r,'cross powers through first code')
    for name,(j,q) in report['side_counts'].items():
        width=int(name.split(',')[0])
        check(m**(5*width)>j**d,'stronger auxiliary rate')
    family=read(DATA/'templates.json')['result']
    direct=read(DATA/'direct.json')['result']
    j=codefloor(direct)
    coeff={int(k):int(v) for k,v in family['renewal']['coefficients'].items()}
    z=int(bracket(coeff,places).replace('.',''))
    concrete=read(DATA/'finite.json')
    h=codefloor(dict(M=concrete['size700'],dimension=700))
    ps=int(concrete['M_hex'],16)
    pn=concrete['dimension']
    # Fixed-point powers with outward rounding. At every multiplication
    # the two integers divided by precision enclose the true product.
    # This is much smaller than a full 1.5-million-digit power.
    precision=10**(places+30)
    def power(a,n):
        x=y=a*(precision//scale)
        l=h=precision
        while n:
            if n&1:
                l,h=l*x//precision,(h*y+precision-1)//precision
            n//=2
            if n:
                x,y=x*x//precision,(y*y+precision-1)//precision
        return l,h
    def large_integer(size,d):
        cut=lower_grid(lambda p:power(p,d)[1]<size*precision,3*scale,7*scale//2)
        check(power(cut,d)[1]<size*precision<power(cut+1,d)[0],'large finite interval')
        return cut
    y=large_integer(ps,pn)
    extra_finite=read(DATA/'extended.json')
    s700=codefloor(dict(M=extra_finite['size700'],dimension=700))
    cross=extra_finite['crossing']
    s7=large_integer(int(cross['M_hex'],16),cross['dimension'])
    s42=large_integer(int(extra_finite['M_hex'],16),extra_finite['dimension'])
    deep=read(DATA/'interior.json')['result']
    w=int(bracket({int(k):int(v) for k,v in deep['coefficients'].items()},places).replace('.',''))
    last=read(DATA/'forest.json')['result']
    nu=int(bracket({int(k):int(v) for k,v in last['coefficients'].items()},places).replace('.',''))
    four=read(DATA/'split.json')
    last700=codefloor(dict(M=four['size700'],dimension=700))
    last42=large_integer(int(four['M_hex'],16),four['dimension'])
    check(h<s700<y and z<s7<s42<w<nu<t,'refined bounds')
    check(s700<=last700 and s42<last42<nu,'finite split bounds')
    check(pn==42000 and ps>int(concrete['size700'])**60 and
          int(concrete['size700'])>int(direct['M'])**2>m,'finite powers')
    check(a<j<h<y<z<t,'order of endpoints')
    truth=read(DATA/'truth.json')['codes']
    for name,r0 in [*extra.items(),('casey',competitor),('prior_700',report),
                    *(('truth_'+v['name'],v) for v in truth)]:
        k0,e0=int(r0['M']),r0['dimension']
        check(int(direct['M'])**e0 > k0**350 and z**e0 > k0*scale**e0,
              'new comparison '+name)
        floor=codefloor(r0)
        comparisons.setdefault(name,{'rate':interval(floor)})
        comparisons[name]['gain_from_templates']=interval(z-floor-1,2)
        comparisons[name]['gain_from_refinement']=interval(w-floor-1,2)
        comparisons[name]['gain_from_split']=interval(nu-floor-1,2)
    return {'forest_root':interval(nu),'gain_over_refinement':interval(nu-w-1,2),
            'length_700_split':interval(last700),'length_42000_split':interval(last42),
            'refined_root':interval(w),'template_root':interval(z),
            'gain_over_template_root':interval(w-z-1,2),
            'length_700_extended':interval(s700),'length_7000_extended':interval(s7),
            'length_42000_extended':interval(s42),'length_350':interval(j),
            'length_700_refilled':interval(h),'length_42000':interval(y),
            'gain_over_prior_700':interval(nu-a-1,2),
            'prior_code_rate':interval(a),'comparisons':comparisons,'comparator_rate':interval(b),
            'first_code_rate':interval(c),'prior_gain_over_first':interval(a-c-1,2),
            'lovasz':interval(t),'gain_over_casey':interval(nu-b-1,2),
            'remaining_interval_width':interval(t-nu-1,2)}


if __name__=='__main__':
    print(json.dumps(calculate(),indent=2))
