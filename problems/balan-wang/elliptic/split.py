"""Rational bounds on the optimal rate for unequal two-circle grids.

Each line of tangents.txt specifies only trial arguments. No stored function
value or search result is trusted. The proof is in the manuscript.
"""
from pathlib import Path
from rate import F,D,q,evaluate,exp,require

SPLIT=F('0.10949385')
ASPECT=F('0.83455949927514')
CUTOFF=F('0.1442333344359763')
LOW=F('0.73725227761545')
HIGH=F('0.73725227761580')


def functions(s,t,b):
    require(0<=s<1 and 0<=b<=F(1,4),'argument range')
    a=(s/2+(1-s)*b)/(1+s)
    require(0<=a<=F(1,4),'derived cutoff')
    _,h,d=evaluate(t,F(1,4))
    _,k,e=evaluate(2*t,F(1,4))
    g0,h0,d0=evaluate(t,a)
    g1,h1,d1=evaluate(t,b)
    s=q(s)
    u=(1-s)*h+2*s*k
    du=(1-s)*d+4*s*e
    w=((1+s)*h0+(1-s)*h1)/2
    dw=((1+s)*d0+(1-s)*d1)/2
    slope=2*(1-s)*(g0+g1)
    return u,du,w,dw,slope


def line(s,t,b):
    u,du,w,dw,_=functions(s,t,b)
    require(du.b<0 and dw.a>0,'opposite slopes')
    return u-LOW-du*t,du,w-LOW-dw*t,dw


def mix(x,y):
    return x[0]*y[3]-x[1]*y[2]


def check(path=Path(__file__).with_name('tangents.txt')):
    data=[tuple(map(F,row.split())) for row in path.read_text().splitlines()]
    require(data and data[0][0]==0 and data[-1][0]==F(27,100),'coverage endpoints')
    # H(t,1/4) has limit 4 integral_0^(1/4) log(2 cos(pi x)) dx.
    # With an exponentially small nome this limit could be evaluated by
    # direct truncation. Instead reuse the log-cosine routine below.
    from rate import LN2,PI,TAN,error
    a=q(F(1,4))
    v=q(1)
    z=PI*a*PI*a
    p=LN2*a
    for j,c in enumerate(TAN[1:],1):
        v*=z
        p-=c*v*a/(2*j*(2*j+1))
    p+=error(F(4,5)**292/(1-F(4,5)**2))
    require((4*p*F(127,100)-F(74,100)).a>0,'large imbalance bound')
    previous=None
    for s,t,b in data:
        x=line(s,t,b)
        require(mix(x,x).a>0,'endpoint')
        if previous is not None:
            ss,y=previous
            require(ss<s,'ordered coverage')
            require((mix(x,y)+mix(y,x)).a>0,'interior')
        previous=s,x
    u,_,w,_,slope=functions(SPLIT,ASPECT,CUTOFF)
    # Concavity in b bounds the best possible W by its tangent line.
    bound=q(F(max(-slope.a,slope.b),D))/4
    require((u-HIGH).b<0 and (w+bound-HIGH).b<0,'candidate upper')
    x=exp(-q(HIGH))
    y=exp(-q(LOW))
    require(x.a>q(F('0.4784266948571')).b and y.b<q(F('0.4784266948574')).a,
            'optimized base bracket')
    print(len(data)-1,'intervals cover [0,0.27], larger imbalances excluded')
    print('candidate exponent terms',u,w,'upper correction',bound)
    print('base between',x,'and',y)


if __name__=='__main__':
    check()
