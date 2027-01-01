"""Independent comparison to literal exact cover in the study cell."""
from collections import Counter
from itertools import product,combinations
from random import Random
from functools import lru_cache

import cell_solver as cs
from cell_solver import Cell,Impossible
assert __debug__
stats=Counter()
rng=Random(386)

def direct(a,b,W,H,sides,corners,all_orders=None):
    def footprint(rect):
        x,y,u,v=rect
        assert 0<=x<=W-u and 0<=y<=H-v
        return (((1<<(v*W))-1)//((1<<W)-1)) * ((1<<u)-1)<<x<<y*W
    @lru_cache(None)
    def fill(mask):
        if not mask:return [()]
        key=(mask&-mask).bit_length()-1
        y,x=divmod(key,W)
        out=[]
        for u,v in [(a,b),(b,a)]:
            if x+u>W or y+v>H:continue
            r=x,y,u,v
            f=footprint(r)
            if f&mask!=f:continue
            for t in fill(mask^f):out.append((r,)+t)
        return out
    def options(s):
        data=sides[s]
        if data is None:
            yield 0,{}
            return
        length=tuple(len(l) for l in data)
        for prefix in combinations(range(sum(length)),length[0]):
            A=set(prefix)
            i=j=0
            used=0
            order={}
            x=corners[(0,1,0,2)[s]][1-s//2]
            for t in range(sum(length)):
                if t in A:
                    h,p=a,data[0][i]
                    for k in range(length[1]):order[s,i,k]=int(j<=k)
                    i+=1
                else:
                    h,p=b,data[1][j]
                    j+=1
                if s<2:
                    box=0 if s==0 else W-p,x,p,h
                else:
                    box=x,0 if s==2 else H-p,h,p
                if p:used|=footprint(box)
                x+=h
            yield used,order
    mask=(1<<(W*H))-1
    for j,(u,v) in enumerate(corners):
        if u*v:
            occupied=footprint((W-u if j%2 else 0,H-v if j//2 else 0,u,v))
            if mask&occupied!=occupied:
                return {}
            mask^=occupied
    answers={}
    for seq in product(*(options(s) for s in range(4))):
        order={}
        for k,z in seq:order.update(z)
        if all_orders is not None:all_orders.append(order)
        free=mask
        for k,z in seq:
            if free&k!=k:break
            free^=k
        else:
            fillings=fill(free)
            assert len(fillings)<=1
            if fillings:
                answers[tuple(sorted(order.items()))]=set(fillings[0])
        stats['individual shuffles']+=1
    fill.cache_clear()
    return answers

def validate(data,constructed=False):
    all_orders=[]
    answers=direct(*data,all_orders=all_orders)
    a,b,W,H=data[:4]
    stats['below two long sides']+=int(min(W,H)<2*b)
    stats['at or above half period']+=int(2*max(W,H)>=a*b)
    if constructed:assert answers,data
    model=None
    try:
        model=Cell(*data)
        model.F.solve()
    except Impossible:
        assert not answers,data
        stats['negative cells']+=1
        return
    assert answers,data
    stats['positive cells']+=1
    stats['varying cells']+=len(answers)>1
    stats['nonempty corners']+=sum(int(s*t>0) for s,t in data[-1])
    stats['walls']+=sum(s is None for s in data[-2])
    represented=0
    trial=cs.assignments(model.F.keys) if len(model.F.keys)<=10 else all_orders
    for ans in trial:
        if model.F.bad(ans):continue
        T=model.placement(ans)
        assert answers[tuple(sorted(ans.items()))]==set(T)
        represented+=1
    assert represented==len(answers),data
    stats['positive shuffles']+=represented
    stats['tiles']+=sum(map(len,answers.values()))
    for a in [None]+[dict(t) for t in list(answers)[:2]]:
        assert tuple(sorted(model.F.solve(a).items())) in answers

def random_patch(a,b,W,H,kind):
    P=a*b
    T=[]
    # Four quadrants with independent orientation choices.
    for i,j in product((0,1),repeat=2):
        u,v=(a,b) if (i+j+kind)%2 else (b,a)
        for x in range(i*P,(i+1)*P,u):
            for y in range(j*P,(j+1)*P,v):
                T.append((x,y,u,v))
    X=P-rng.randint(1,W)
    Y=P-rng.randint(1,H)
    if kind==2:
        # Rows extending through the entire window.
        T=[]
        pos=0
        while pos<2*P:
            u,v=rng.choice([(a,b),(b,a)])
            for x in range(0,2*P,u):T.append((x,pos,u,v))
            pos+=v
    if kind==3:
        T=[(y,x,v,u) for x,y,u,v in T]
    def at(i,j):
        for x,y,u,v in T:
            if x<=i<x+u and y<=j<y+v:return x-X,y-Y,u,v
        assert False
    corners=[]
    for x,y in product((-1,H),(-1,W)):
        L,B,w,h=at(X+y,Y+x)
        corners.append((L+w if y==-1 else W-L,B+h if x==-1 else H-B))
    sides=[]
    for s in range(4):
        low=corners[(0,1,0,2)[s]][1-s//2]
        top=(H if s<2 else W)-corners[(2,3,1,3)[s]][1-s//2]
        lists=[[],[]]
        while low<top:
            x,y,w,h=at(X+[-1,W,low,low][s],Y+[low,low,-1,H][s])
            l=h if s<2 else w
            depth=[x+w,W-x,y+h,H-y][s]
            lists[int(l==b)].append(depth)
            low+=l
        assert low==top
        sides.append(tuple(tuple(q) for q in lists))
    return a,b,W,H,sides,corners

def checker():
    for a,b in [(6,7),(7,8),(7,9),(8,11),(9,10)]:
        for step in range(22):
            W,H=[rng.randint(2*b,min(4*b,(a*b-1)//2)) for _ in (0,1)]
            data=random_patch(a,b,W,H,step%4)
            validate(data,True)
            a1,b1,W,H,F,C=data
            q=rng.randrange(4)
            bad=list(F)
            bad[q]=tuple(tuple(rng.randrange(u) for d in p) for u,p in zip((b,a),F[q]))
            validate((a1,b1,W,H,bad,C))
        print('passed',a,b,dict(stats),flush=True)

def widened():
    # Include all lengths from b to ab-1 and both ends of the new range.
    for a,b in [(2,3),(3,4),(4,5),(4,7),(5,6),(5,7),(6,7)]:
        for step in range(35):
            choices=[b,b+1,2*b-1,a*b-1,a*b-2]
            W,H=[rng.choice(choices) if step<8 else rng.randrange(b,a*b)
                 for k in range(2)]
            data=random_patch(a,b,W,H,step%4)
            validate(data,True)
            _,_,_,_,F,C=data
            bad=list(F)
            s=rng.choice([i for i in range(4) if F[i][0] or F[i][1]] or [0])
            bad[s]=tuple(tuple(rng.randrange(u) for _ in p) for u,p in zip((b,a),F[s]))
            validate((a,b,W,H,bad,C))
        print('wider',a,b,dict(stats),flush=True)
    for a,b in [(2,3),(3,5),(4,7),(6,7)]:
        for w in range(1,b):
            # Entirely filled from a side (zero depth at the opposite side).
            for p in range(w+1):
                validate((a,b,w,a,[((p,),()),((w-p,),()),None,None],[(0,0)]*4),True)
                if p:
                    validate((a,b,w,a,[((p,),()),((w+1-p,),()),None,None],[(0,0)]*4))
                validate((a,b,a,w,[None,None,((p,),()),((w-p,),())],[(0,0)]*4),True)
        # Two diagonal corner prescriptions cover a common unit cell.
        validate((a,b,1,1,[((),())]*4,[(1,1),(0,0),(0,0),(1,1)]))

    huge=(1<<180)+1
    validate((3,huge,6,6,[((6,6),()),None,None,None],[(0,0)]*4),True)
    validate((3,huge,6,6,[((6,5),()),None,None,None],[(0,0)]*4))

def tables():
    for u,v,c in product((0,1),(0,1),(0,1,2)):
        keys=tuple(range(4))
        rows=[]
        for x in product((0,1),repeat=4):
            l,r,d,t=x
            X=d+t-u
            Y=l+r-v
            if min(X,Y)>=0 and max(X,Y)<=1 and X*Y==l+d-c:
                rows.append(x)
        for x in product((0,1),repeat=4):
            if x in rows:continue
            assert any(not any((z[i],z[j])==(x[i],x[j]) for z in rows)
                       for i,j in combinations(keys,2))
        print('truth table',u,v,c,len(rows),flush=True)

def opening():
    X=(9,10,28,27,[((1,),(1,)),((8,),(0,)),((1,),(1,)),((6,),(7,))],
       [(1,1),(8,1),(1,7),(8,7)])
    model=Cell(*X)
    real=direct(*X)
    assert len(real)==12
    for z in cs.assignments(model.F.keys):
        x=tuple(z[s,0,0]^(s>=2) for s in range(4))
        possible=not (x[1] and x[3])
        assert possible==(not model.F.bad(z))==(tuple(sorted(z.items())) in real)
        if x==(0,0,1,1):
            print('figure tiles',sorted(model.placement(z)))
    for walls in [(0,2),(1,2),(0,3),(1,3),(0,1,2,3)]:
        a,b=6,7
        sides=[None if s in walls else ((0,), (0,0)) for s in range(4)]
        validate((a,b,20,20,sides,[(0,0)]*4))
    validate((6,7,18,14,[None]*4,[(0,0)]*4),True)

if __name__=='__main__':
    tables()
    opening()
    checker()
    widened()
    print('PASS',dict(stats))
