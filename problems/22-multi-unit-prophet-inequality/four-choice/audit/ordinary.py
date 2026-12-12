"""Test saved dyadic witnesses. Replace the escape with one finite positive atom."""
from pathlib import Path
from math import comb
from bisect import bisect_right
from fractions import Fraction

U=1<<61
Q=1<<128
P=Q*U
S=1<<448
def powbound(a,den,m,upper):
    # Integer floor or ceiling after each product. Store bounds in units of 1/S.
    p=S
    assert 0<=a<=den and S%den==0
    for bit in bin(m)[2:]:
        p=(p*p+(S-1 if upper else 0))//S
        if bit=="1":
            p=(p*a+(den-1 if upper else 0))//den
    return p
def layer(n,t,den,d,upper):
    # Return an outward bound in 1/(S*den^4) on the tangent to B_n at t/den,
    # evaluated at (t+d)/den. Keep the binomial probabilities as written.
    a=den-t
    f=sum(comb(n,j)*(4-j)*t**j*a**(4-j) for j in range(4))
    if d:
        f-=d*n*sum(comb(n-1,j)*t**j*a**(3-j) for j in range(4))
    pow_up=(f<0)==upper
    return 4*S*den**4-f*powbound(a,den,n-4,pow_up)
def one(n,lo,hi,witness):
    pars,q,t,p,y=[list(map(int,r.split())) for r in witness.read_text().splitlines()]
    nn,c,l=pars
    assert (n,lo)==(nn,l) and 0<c<=U
    assert all(len(a)==4*(n-4) and 0<=min(a)<=max(a)<=U for a in [q,p,y,t])
    # Event tree grouped by the number of unfilled slots, one observation per step.
    live=[0,0,0,0,S]
    occ=[]
    forced=0
    for i in range(n,0,-1):
        nxt=[0]*5
        for j in range(1,5):
            if i<j or i-j>n-4:
                assert live[j]==0
            elif i==j:
                forced+=live[j]
                nxt[j-1]+=live[j]
            else:
                a=q[(j-1)*(n-4)+i-j-1]
                occ.append((a,live[j]))
                nxt[j-1]+=live[j]*a//U
                nxt[j]+=live[j]*(U-a)//U
        live=nxt
    assert len(occ)==len(t)
    occ.sort()
    running=sum(m for _,m in occ)+forced
    assert running*U>=lo*n*S
    base=0
    slacks=[]
    for i,(a,m) in enumerate(occ):
        running-=m
        base+=a*m
        b=occ[i+1][0] if i+1<len(occ) else U
        for x in (a,b):
            upper=layer(n,t[i],U,x-t[i],True)
            slacks.append((base+running*x)*U**4-lo*upper)
    assert running==forced and min(slacks)>=0
    # Ordinary positive mean finite law. Draw the body with probability 1-1/Q.
    # Otherwise observe the height c*Q/U, with no separate escape credit.
    assert p==sorted(p)
    atoms=sorted([(y0,(b-a)*(Q-1)) for y0,a,b in zip(y,[0]+p,p)]+[(0,(U-p[-1])*(Q-1)),(Q*c,U)])
    heights=[]
    total=[0]
    sums=[0]
    prophet=0
    old=0
    for x,m in atoms:
        if x>old:
            prophet+=(x-old)*layer(n,P-total[-1],P,0,False)
        old=x
        heights.append(x)
        total.append(total[-1]+m)
        sums.append(sums[-1]+m*x)
    assert total[-1]==P and prophet>0
    v=[0]*5
    for _ in range(n):
        nxt=[0]
        for accept,wait in zip(v,v[1:]):
            k=bisect_right(heights,(wait-accept)*U//S)
            score=total[k]*wait+(P-total[k])*accept+(sums[-1]-sums[k])*(S//U)
            nxt.append((score+P-1)//P)
        v=nxt
    # v[-1]/S is an online upper bound, prophet/(U*S*P^4) a prophet lower bound.
    excess=hi*prophet-v[-1]*U**2*P**4
    assert excess>=0, n
    print(n,'min coverage slack',float(Fraction(min(slacks),S*U**5)),
          'ordinary ratio upper slack',float(Fraction(excess,U*prophet)),flush=True)
def verify():
    from sys import argv
    from subprocess import run
    from tempfile import NamedTemporaryFile
    program=Path(argv[1]).resolve()
    assert len(argv)==2 or (len(argv)==3 and argv[2]=='--all')
    inputs=range(5,1801) if len(argv)==3 else (5,6,507,508,1799,1800)
    previous=U
    # Keep the last witness with the diagnostics. Reuse the file at each horizon.
    with NamedTemporaryFile(prefix='ordinary.',dir=Path.cwd(),delete=False) as tmp:
        witness=Path(tmp.name)
    print('witness file',witness,flush=True)
    for n in inputs:
        row=run([str(program),'../seed.txt',str(n),str(n),'.08',str(witness)],
                check=True,text=True,capture_output=True)
        k,lo,hi=map(int,row.stdout.split())
        assert n==k and 0<lo<=hi<=U
        if len(argv)==3:
            assert (previous-hi)*200*n*n>=U
            previous=lo
        one(n,lo,hi,witness)
    print('ordinary-law certificates verified',len(inputs))
if __name__=='__main__':
    verify()
