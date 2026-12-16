"""Independent support and two-end checks with a shifted-end negative control."""
from support import expected,ones,reverse

def ends():
    cases=0
    for y in range(3,32,2):
        for k in (2,3,5,11,38):
            m=4*y*k+1
            w=4*y
            p,q=expected(m,y)
            a,b=p&ones(w),q&ones(w)
            assert a^b==ones(w)
            for u,v in [(p,b),(q,a)]:
                r=reverse(v,w)<<(k*w+1)
                tr=r^(r<<y)^(r>>y)
                assert (u^(u<<w))==(u&ones(w))^tr
                assert (u^(u<<w))!=(u&ones(w))^(tr>>w)
            t=1<<y
            u=t^(1<<(3*y))
            assert a^(a<<2)==1^(1<<w)^u^(u<<1)^(5<<(2*y))
            cases+=1
    print("Exact support and low/high identities",cases)


if __name__=='__main__':
    if not __debug__: raise RuntimeError("run with assertions enabled")
    ends()
