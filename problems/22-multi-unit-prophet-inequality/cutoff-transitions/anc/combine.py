"""Check the orientations and coverage of all numerical certificates.

Full verification requires recomputing the local bounds with replay.sh.
"""
from pathlib import Path
from math import comb, isqrt
import sys

S=10**12


def need(ok,msg):
    if not ok:
        raise ArithmeticError(msg)


def rows(folder,name):
    return [t.split() for t in (folder/(name+".txt")).read_text().splitlines()]


def keys(values,domain):
    need([v[0] for v in values]==list(domain),"index set")


def data(base,name):
    return [tuple(map(int,x)) for x in rows(base,name)]


def cap(m,v,p,D,lower):
    x=m*v*(D-p)**(m+1)*(D+(m+1)*p)
    y=2*(S-v)*D**(m+2)
    need(0<p<D and ((x>y) if lower else (x<=y)),"separator")


def upper(p,u,m):
    delta=2*(S-p)-u
    need(delta>0,"nonpositive slack")
    if m<=31:
        need((400*delta)**2*(m+2)>2*m*S*S,"target margin")


def pair_check(out):
    prices=data(out,"prices")
    keys(prices,list(range(2,87))+[100,133,180,253])
    vals={m:l for m,l,u,p,c,R in prices}
    hi={m:u for m,l,u,p,c,R in prices}
    need(all(0<vals[m]<=hi[m]<=S for m in vals),"ratio sides")
    need((vals[36],hi[36])==(844281866507,844281866509),"38 draws")
    need(vals[253]>838200000000,"tail anchor")
    ordinary=data(out,"ordinary")
    keys(ordinary,sorted(vals))
    inputs={m:p for m,l,u,p,c,N in ordinary}
    lo={m:l for m,l,u,p,c,N in ordinary}
    other={m:u for m,l,u,p,c,N in ordinary}
    for m,l,u,p,c,N in ordinary:
        need(0<l<=u<=S and l<=hi[m] and vals[m]<=u,"ordinary bounds")
        need((m<=37)==(N>0),"support")
        if m<=36:
            need(2*(S-u)==c,"ordinary loss")
            cap(m,u,p,S,False)
            cap(m,u,p-1,S,True)
    need((lo[36],other[36])==(844281866507,844281866509),"direct 38")
    need(lo[253]>838200000000,"direct anchor")
    for m in range(2,37):
        gap=lo[m]-other[m+1]
        T=m+2
        need(gap>0 and (400*T*gap)**2*(T+1)*(T-1)>2*S*S,"strict adjacent infima")
    first=data(out,"pair")
    second=data(out,"alternate")
    keys(first,range(2,37))
    keys(second,range(2,37))
    for main,alt,price in zip(first,second,prices):
        m,R,p,u,c,d,h,w,short=main
        need(price==(m,vals[m],hi[m],p,c,R),"main input")
        need(c==2*(S-hi[m]) and c-u==d and 0<u<S,"main cost")
        need(h>0 and w>0 and 0<=short<=w,"panel record")
        cap(m,hi[m],p,S,False)
        cap(m,hi[m],p-1,S,True)
        upper(hi[m],u,m)
        _,r,p2,z,g,t=alt
        need(inputs[m]==p2,"alternate input")
        need(r>0 and t>0 and 0<z*100<S and g==2*(S-other[m])-100*z,"alternate record")
        upper(other[m],100*z,m)
    need(first[-1][3]==311308463266,"upper example")
    lower=data(out,"two")
    keys(lower,range(32,512))
    for m,v,p,z,c,d in lower:
        need(v==next((vals[i] for i in sorted(vals) if i>=m),827000000000),"anchor")
        need(c==2*(S-v) and d==z-c and z>0,"policy")
        cap(m,v,p,4000000,True)
        need(p%4==0,"policy resolution")
        cap(m,v,p+4,4000000,False)
        v2=next((lo[i] for i in sorted(lo) if i>=m),827000000000)
        cap(m,v2,p,4000000,True)
        d2=z-2*(S-v2)
        if m>=37:
            need(min(d,d2)>0,"loss")
        else:
            need(max(d,d2)<0 and (400*min(d,d2))**2*(m+2)<2*m*S*S,"margin failure")
    table=[306441593020,307727884755,308977303666,310108618663,
           311071031026,312192668985,313198576880]
    need([t[3] for t in lower[:7]]==table and lower[5][-1]>380000000,"policy table")
    print("36 finite laws and 89 policies, including 35 strict adjacent comparisons")
    print("Upper tests at 35 horizons in both implementations")
    print("Lower tests at",len(lower),"horizons, of which",len(lower)-5,"exceed the loss")
    print("Loss threshold: N = 38 to 39")
    print("Margin threshold: N = 33 to 34")


def allowance(k,m):
    t=k*m*(k+m)
    u=15015*t-1500*m*m-10000*k*m-10300*k*k
    v=11750*k*m*m
    return (v*S+isqrt(k*m*(S*u)**2//(k+m)))//(100000*t)


def free_price(k,m,z,p,below):
    den=10**6
    n=k+m
    short=sum(comb(n,i)*p**i*(den-p)**(n-i) for i in range(k))
    a,b=m*(k*S-z)*short,k*z*den**n
    need((a>b) if below else (a<=b),"threshold on proposed loss")


def many(out):
    records=rows(out,"upper")
    need(len(records)==81 and records[-1]==["Paid","353183361153","9970046821",
                                              "363153407974"],"debit")
    need(records[-2]=="Validated 3276 pairs, 328837 grid steps".split(),"grid counts")
    universe={(l,m) for m in range(13,18) for l in range(4,44*m)}
    exceptions={(4,15),(4,16),(4,17),(5,17)}
    seen=set()
    steps=0
    for z in records[:-2]:
        l,k,m,R,p,root,h,d,c=map(int,z)
        need(13<=m<=17 and 4<=l<=k<44*m and 0<p<10**6 and R>0,"endpoints")
        need(root<=h==allowance(l,m) and c==h+d-1,"allowance")
        need(d==isqrt(l*m*S*S//(l+m))//400,"scale")
        free_price(k,m,c,p,False)
        steps+=(m-1)*((m-1)*R+1)
        for a in range(l,k+1):
            need((a,m) not in seen,"overlap")
            seen.add((a,m))
    need(seen==universe-exceptions and len(seen)==3276 and steps==328837,"coverage")
    print(len(records)-2,"upper intervals covering",len(seen),"pairs in",steps,"steps")
    witnesses=rows(out,"lower")
    groups=total=bound=0
    lines=[]
    pivots=[]
    values={}
    for row in witnesses:
        if row[0]=="lines":
            k,l,u,p,b,j,n,z,d=map(int,row[1:])
            need(15<=l<=u<=179 and 0<b<=l and 0<j<=38 and n>0,"line")
            total+=n
            bound=max(bound,j)
            groups+=1
            for m in range(l,u+1):
                lines.append((k,m))
                values[k,m]=(p,b,j,z)
        else:
            need(row[0]=="pivot","label")
            k,l,b,p,z,d=map(int,row[1:])
            u=l
            need(180<=l<=511 and 0<b<=l,"last rejections")
            pivots.append((k,l))
        need(k in (4,5) and 0<p<10**6,"inputs")
        slack=S
        for m in range(l,u+1):
            h=allowance(k,m)+1
            c=h+isqrt(k*m*S*S//(k+m))//400+1
            free_price(k,m,c,p,True)
            slack=min(slack,z-h)
        need(slack==d>0,"lower bound")
    need(lines==[(k,m) for k,a in [(4,15),(5,17)] for m in range(a,180)],"groups")
    need(pivots==[(k,m) for k in (4,5) for m in range(180,512)],"pivots")
    need((groups,total,bound)==(49,27809,38),"counts")
    need([values[x] for x in sorted(exceptions)]==
         [(395153,9,22,342659719670),(380882,10,27,348145868284),
          (367678,11,32,353246505624),(405064,11,38,370266673773)],"exceptions")
    print(groups,"groups with",total,"noninitial lines and at most",bound,"selections")
    print(len(lines)+len(pivots),"opposite comparisons, including all four exceptions")


if __name__=="__main__":
    if len(sys.argv)!=2:
        raise SystemExit("Usage: python3 -I -B combine.py directory")
    folder=Path(sys.argv[1])
    pair_check(folder)
    many(folder)
