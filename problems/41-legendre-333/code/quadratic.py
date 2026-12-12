"""Evaluate the two nineteenth-power symbols over the quadratic base."""
def prepare(p):
    d=next(i for i in range(2,p)if pow(i,(p-1)//2,p)==p-1)
    def add(x,y):return ((x[0]+y[0])%p,(x[1]+y[1])%p)
    def neg(x):return ((-x[0])%p,(-x[1])%p)
    def mul(x,y):return ((x[0]*y[0]+d*x[1]*y[1])%p,(x[0]*y[1]+x[1]*y[0])%p)
    def power(x,n):
        v=(1,0)
        while n:
            if n&1:v=mul(v,x)
            x=mul(x,x);n//=2
        return v
    def trace(s,n):
        u,v=(2,0),s
        for b in bin(n)[2:]:
            z=add(mul(u,v),neg(s))
            if b=='1':u,v=z,add(mul(v,v),(-2,0))
            else:u,v=add(mul(u,u),(-2,0)),z
        return u
    return (d,add,neg,mul,power,trace)

def find(p):
    d,add,neg,mul,power,trace=prepare(p)
    ONE=(1,0);ZERO=(0,0)
    w=next(t for a in range(1,p)if (t:=power((a,1),(p*p-1)//3))!=ONE)
    for m in range(p):
        a=(m,1)
        if power(add(mul(a,a),(-4,0)),(p*p-1)//2)==ONE:continue
        s=trace(a,(p*p+1)//37)
        if s!=(2,0):break
    assert s!=(2,0) and trace(s,37)==(2,0) and power(w,3)==ONE
    def conv(a,b):
        v=[ZERO]*19
        for i,t in enumerate(a):
            if t==ZERO:continue
            for j,r in enumerate(b):
                if r!=ZERO:
                    k=(i+j)%19
                    v[k]=add(v[k],mul(t,r))
        return v
    E=[ONE]+[ZERO]*18
    def pw(x,n):
        v=E
        while n:
            if n&1:v=conv(v,x)
            n//=2
            if n:x=conv(x,x)
        return v
    e=1
    while pow(p*p,e,19)!=1:e+=1
    result=[]
    for h in (14,9):
        v=E
        u=s
        for j in range(18):
            for i in (1,-1):
                z=power(w,i%3)
                c=[ONE,neg(mul(z,u)),mul(z,z)]+[ZERO]*16
                v=conv(v,pw(c,i*pow(h,j,19)%19))
            u=add(mul(u,u),(-2,0))
        val=E
        for j in range(1,19):
            k=pow(j,-1,19)
            val=conv(val,pw([v[i*k%19]for i in range(19)],k))
        val=pw(val,(p**(2*e)-1)//19)
        result.append(next(i for i in range(19) if all(add(x,(-1,0) if j==i else ZERO)==val[(i+1)%19]for j,x in enumerate(val))))
    return d,s,w,result
