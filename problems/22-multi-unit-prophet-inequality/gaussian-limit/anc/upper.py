"""Upper bound by a causal, randomly rounded Brownian controller.

Run with python3 -I -B. The table is a candidate, all mass, error and
objective bounds are checked here. The convolution uses exact Decimal
multiplication of integers and tests for any loss of significance.
"""
from decimal import Decimal,localcontext,Inexact
from fractions import Fraction as F
from pathlib import Path
from runpy import run_path
import json

root=Path(__file__).resolve().parent
normal=run_path(str(root/'normal.py'))
moments,require=normal['moments'],normal['require']
B,M,D,L=512,512,10**23,5*512
scale=10000
stride=M//64
units=stride*scale


def kernel():
    """Stochastic rounding puts mass at j equal to a second difference."""
    calls=[moments(F(M*M,B),j)[4:] for j in range(216)]
    k=[max(0,((1+2*calls[1][0]-2*calls[0][1])*D)//1)]
    for j in range(1,len(calls)-1):
        k.append(max(0,((calls[j-1][0]+calls[j+1][0]-2*calls[j][1])*D)//1))
    k=k[:0:-1]+k
    require(len(k)==429 and 0<=D-sum(k)<=10**5,'noise mass')
    return k


def product(p,q):
    width=48
    require(0<=min(p) and sum(p)<=D and 0<=min(q) and sum(q)<=D,'mass')
    def pack(z):
        return Decimal(''.join(str(x).zfill(width) for x in z))
    n=width*(len(p)+len(q))
    with localcontext() as ctx:
        ctx.prec=n
        ctx.Emax=n+1
        ctx.traps[Inexact]=True
        data=format(pack(p)*pack(q),'f').zfill(n-width)
    require(len(data)==n-width,'convolution length')
    r=len(q)//2
    return [int(data[width*j:width*(j+1)])//D for j in range(r,r+len(p))]


def propagate(table):
    require((table['T'],table['step'],table['units'])==(B,64,scale),'controller scales')
    rows=table['actions']
    require(len(rows)==B,'steps')
    w=[0]*(2*L+1)
    w[L]=D
    pop=[0]*(4*units+1)
    k=kernel()
    print('kernel width and lost units',len(k),D-sum(k),flush=True)
    for i,row in enumerate(rows):
        require(len(row)==321 and row[0]==0 and all(
            type(x) is int and 0<=x<=4*scale for x in row),'action range')
        require(w==w[::-1] and 0<sum(w)<=D,'position mass')
        shift=[0]*len(w)
        for j,count in enumerate(w):
            if count==0:
                continue
            b,r=divmod(abs(j-L),stride)
            a=(stride-r)*row[b]+(r*row[b+1] if r else 0)
            pop[a]+=count
            # In mesh units B=M, so the conditional mean displacement is -U.
            left,f=divmod(j*units+(a if j<L else -a),units)
            require(0<=left<=2*L and (left<2*L or f==0),'shift')
            shift[left]+=count*(units-f)//units
            if f:
                shift[left+1]+=count*f//units
        w=product(shift,k)
        if (i+1)%128==0:
            print('step and lost units',i+1,D-sum(w),flush=True)
    require(w==w[::-1] and 0<sum(w)<=D,'terminal mass')
    loss=D-sum(w)
    require(0<=B*D-sum(pop)<=B*loss,'pooled mass')
    return w,pop,loss


def main():
    table=json.loads((root/'controller.json').read_text())
    w,pop,loss=propagate(table)
    retained=F(sum(j*w[j+L] for j in range(1,L+1)),M*D)
    print('retained positive part, ceiling at 1e-10',-((-retained*10**10)//1),flush=True)
    require(10**10*loss<D and 10**6*retained<157467,'terminal bounds')
    step=units//100
    mass=total=0
    worst=-1
    for j in range(len(pop)-1,-1,-1):
        mass+=pop[j]
        total+=j*pop[j]
        if j%step==0:
            strike=F(j,units)
            call=F(total-j*mass,2*units*B*D)+F(2*loss,D)
            worst=max(worst,call-moments(1,strike)[4])
    print('missing mass, ceiling at 1e-15',-((-loss*10**15)//D))
    print('grid call excess, ceiling at 1e-10',-((-worst*10**10)//1))
    require(10**6*worst<17,'grid calls')
    require(4+2*F(B,M)==6 and moments(1,6)[5]<F(1,10**9),'lost path bound')
    require(F(157467+17+5,10**6)+F(12,10**10)+F(1,10**9)<F(63,400),'final bound')
    print('Upper bound below 63/400 verified.')


if __name__=='__main__':
    main()
