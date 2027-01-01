"""Mixed-label column checks, contact orders, and the constructive examples."""
from collections import Counter
from itertools import product
from audit_labeled import cells,shape,exact,check,propagate,add
from audit_rectangle import generated
from stair_reader import boundary
import interfaces as it
import flat_hole as fh
import winding
from core import Frame,generator

stats=Counter()


def example():
    R=(2,2,3,3)
    F=cells((0,0,9,9))-cells(R)
    seen=set()
    for T in exact(F,2,3):
        f=propagate(T,{(0,0):()},3)
        seen.add(f[2,2])
        c2=fh.cut(F,R,2)
        h=propagate(T,{(0,0):()},2,c2.c,c2.q)
        check(h and h[2,2]==())
    check(seen=={((0,2),(1,2)),((1,2),(0,2))})
    stats['outer-compatible southwest labels']=len(seen)
    z=fh.one_rectangle(F,2,3,R)
    check(z is not None and shape(z)==F and len(z)==12)


def framed(b,r,s):
    T=generated(b,r,s)
    F=shape(T)
    x=y=b
    R=x,y,r,s
    dx,dy=r%b,s%b
    sx=1 if dx%2 else -1
    sy=1 if dy%2 else -1
    frame=Frame(dx if sx==1 else b-dx,dy if sy==1 else b-dy)
    root=x+r*(sx<0),y+s*(sy<0)
    data=[];coeffs=[]
    bd=boundary(F)
    for d,n in [(2,sx*sy*(r%2)*(s%2)),(b,sx*sy)]:
        C={((x,j),(x+1,j)):-n for i,k in F if i==x for j in (k,k+1) if j<=y}
        coeffs.append(C)
        f=propagate(T,{root:()},d,C,generator(d,frame))
        check(f is not None)
        data.append({p:f[p] for p in bd})
    lines=[];ranks=[]
    for p,q,i,J in fh.intervals(F):
        if p[1-i] not in {x-1,x,x+1,2*x-1}:continue
        L,order=it.raw(T,2,b,1-i,p[1-i],p[i],q[i])
        certificate=it.certificate(L,2,b,order)
        stats['marked intervals']+=1
        stats['pins']+=sum(map(len,certificate))
        lines.append(L)
        ranks.append(certificate)
    z=it.solve(F,2,b,lines,ranks,data,commutators=tuple(coeffs),frame=frame)
    check(z is not None,(b,r,s,lines,ranks))
    check(shape(z)==F and len(z)==len(T))
    for d,C,f in zip((2,b),coeffs,data):
        check(propagate(z,f,d,C,generator(d,frame)) is not None)
    for L,ranks1 in zip(lines,ranks):
        zL,w=it.raw(z,2,b,*L[:4])
        check(L==zL and it.certificate(zL,2,b,w)==ranks1)
    stats['marked frames']+=1
    z=fh.one_rectangle(F,2,b,R)
    check(z is not None and shape(z)==F and len(z)==len(T))
    stats['axis calls via common entry point']+=1


def invalid():
    for a,b,hole in [(2,4,(2,2,3,3)),(3,4,(2,2,3,3)),(2,3,(0,1,3,3)),
                     (2,3,(1,1,-1,2)),(1,3,(1,1,3,3))]:
        F=cells((0,0,9,9))-cells(hole)
        try:fh.one_rectangle(F,a,b,hole)
        except ValueError:stats['invalid promises']+=1
        else:raise AssertionError((a,b,hole))


def signatures():
    # Check both three-run schedules directly on reachable strip counts.
    # Each state stores the four side-addition counts in L,R,B,T order.
    for d,h in [(2,3),(3,2),(4,3),(5,2),(6,5),(7,3)]:
        for r,s in product(range(1,d+1),repeat=2):
            if r%d and s%d:continue
            reach={(0,0,0,0)}
            for _ in range(d+2):
                for state in list(reach):
                    i,I,l,J=state
                    for idx in range(4):
                        if (s+h*(l+J) if idx<2 else r+h*(i+I))%d:continue
                        z=list(state);z[idx]+=1
                        reach.add(tuple(z))
            for i,I,l,J in reach:
                m,n=i+I,l+J
                w,t=r+m*h,s+n*h
                # Swap axes if needed to make the outer width divisible by d.
                if w%d:
                    W,U,B,L,R,A,C=t,w,r,l,J,i,I
                else:
                    W,U,B,L,R,A,C=w,t,s,i,I,l,J
                check(W%d==0)
                m1,n1=L+R,A+C
                j=(-B*pow(h,-1,d))%d if m1 else 0
                check(j<=n1 and (not j or (W-m1*h)%d==0))
                y1=max(0,j-C)*h
                dx=L*h-W;dy=A*h-U
                actual=add((),((0,-W),(1,-U),(1,A*h-y1),(0,L*h),(1,y1)),d)
                possible={add((),((0,dx),(1,dy)),d),add((),((1,dy),(0,dx)),d)}
                check(actual in possible,(state,d,h,r,s,actual,possible))
                stats['ordered strip signatures']+=1


def main():
    example()
    invalid()
    signatures()
    for b,r,s in [(3,1,1),(3,2,1),(5,3,1),(5,2,3),(5,2,2),(7,3,4),(9,3,5)]:
        framed(b,r,s)
    print('PASS',dict(stats))

if __name__=='__main__':main()
