"""Exact decimal enclosures, with no floating point or transcendental library."""
import json
from verify import DATA, read, check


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
        ('placement','placement.json.gz'),('initial39','initial39.json.gz'),
        ('reported_kawane','reported-kawane.json'))}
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
    return {'code_rate':interval(a),'comparisons':comparisons,'comparator_rate':interval(b),
            'first_code_rate':interval(c),'gain_over_first':interval(a-c-1,2),
            'lovasz':interval(t),'improvement_in_rate':interval(a-b-1,2),
            'remaining_interval_width':interval(t-a-1,2)}


if __name__=='__main__':
    print(json.dumps(calculate(),indent=2))
