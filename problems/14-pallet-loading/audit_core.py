from itertools import product
from collections import Counter
from random import Random
import winding as w
from audit_labeled import check,propagate,shape,exact
from labeled import boundary,extend,Twist,sides,append,plus,inverse
from core import generator,height
from stair_reader import domain
rng=Random(39812)
st=Counter()


def data(T,b):
    F=shape(T)
    bd=boundary(F)
    return F,bd,sides(T)


def simple(T,b,tag='simple'):
    F,bd,graph=data(T,b)
    for origin in [min(bd),rng.choice(sorted(bd))]:
        fa=extend(graph,{origin:()},2)
        fb=extend(graph,{origin:()},b)
        if fa is None or fb is None:return
        labels=({p:fa[p] for p in bd},{p:fb[p] for p in bd})
        trace=[]
        t=w.solve(F,b,labels,trace=trace)
        check(t is not None,(b,T,origin,trace))
        check(len(t)==len(T) and shape(t)==F)
        st[tag]+=1
        st['changed']+=set(T)!=set(t)
        st.update(m for m,_ in trace)


def punctured(T,b,hole):
    F,bd,graph=data(T,b)
    x,y=hole
    C={((x,k),(x+1,k)):-1 for k in {j+u for i,j in F if i==x for u in (0,1) if j+u<=y}}
    fs=[]
    for d in [2,b]:
        tw=Twist(d,generator(d),C)
        f=extend(graph,{hole:()},d,tw)
        check(f is not None,(b,hole,T))
        fs.append({p:f[p] for p in bd})
    trace=[]
    t=w.solve(F,b,fs,(C,C),trace)
    check(t is not None,(b,hole,T,trace))
    check(shape(t)==F and len(t)==len(T))
    st['punctured']+=1
    st['changed']+=set(T)!=set(t)
    st.update(m for m,_ in trace)
    t=w.one_hole(F,b,hole)
    check(t is not None,(b,hole,T))
    check(shape(t)==F and len(t)==len(T))
    st['unlabeled']+=1


def windmill(b):
    # Clockwise four blocks around exactly one missing pixel at (b,b).
    half=(b+1)//2
    s=[(0,2*i,b,2) for i in range(half)]
    t=[(b+2*i,0,2,b) for i in range(half)]
    r=[(b+1,b+2*i,b,2) for i in range(half)]
    u=[(2*i,b+1,2,b) for i in range(half)]
    return s+t+r+u


def main():
    for b in [3,5,7,9,11]:
        T=windmill(b)
        punctured(T,b,(b,b))
        punctured([(y,x,h,v) for x,y,v,h in T],b,(b,b))
        print('Windmills',b,dict(st),flush=True)
        P=T.copy()
        x=-2
        for j in range(3):
            P.append((x,2*j,2,b));x-=2
            P.append((2*b+1+2*j,2*j,2,b))
        punctured(P,b,(b,b))
        for n in range(1,7):
            for k in range(1,5):
                simple([(2*i,b*j,2,b) for i in range(n) for j in range(k)],b,'grid')
        for k in range(55):
            T=[(0,0,2,b)]
            for j in range(1+k%7):
                F=shape(T)
                for _ in range(28):
                    W,H=rng.choice([(b,2),(2,b)])
                    a,c=rng.choice(sorted(F))
                    i,j=rng.choice([(-1,0),(1,0),(0,-1),(0,1)])
                    x=a-W if i==-1 else a+1 if i==1 else a-rng.randrange(W)
                    y=c-H if j==-1 else c+1 if j==1 else c-rng.randrange(H)
                    t=(x,y,W,H)
                    if F.isdisjoint(shape([t])) and domain(F|shape([t])):
                        T.append(t);break
            simple(T,b,'random')
        print('Done',b,dict(st),flush=True)
    print('PASS',dict(st))

if __name__=='__main__':main()
