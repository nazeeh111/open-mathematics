"""Exact examples and independent checks on the output walks."""
from itertools import combinations
from construct import solve, check_cycle, A, B, side
from path import path, cell
from realize import det, base


def lifted(h,center=False):
    """Parabola projection, planar if h is identically zero."""
    n=len(h)
    for t in range(1,2*n*n+2):
        w=[1]*n
        w[0]+=t
        w[1]+=t*t
        d=sum(w)
        x=sum(i*z for i,z in enumerate(w))
        y=sum(i*i*z for i,z in enumerate(w))
        v=[(d*i-x,d*i*i-y,z) for i,z in enumerate(h)]
        if center or all(a*g!=b*f for (a,b,_),(f,g,_) in combinations(v,2)):
            break
    H=1+10*d*d*n**5*(1+max(map(abs,h)))
    return (0,0,-H),(0,0,H),v


def example(h,marked,expected):
    a,b,v=lifted(h)
    width,walk=path(a,b,v,marked)
    answer=solve(a,b,v,marked)
    cost=answer[0] if answer else None
    assert cost==expected,(h,marked,cost,expected)
    print("Rim",len(h),"marks",len(marked),"width",width,
          "path cells",len(walk)-len(marked),"cycle cost",cost)


def square():
    a,b=(0,0,-50000),(0,0,50000)
    v=[(10000,10000,0),(-10000,10000,0),(-10000,-10000,0),(10000,-10000,10000)]
    q=[(9900,11900,-1500),(-10010,0,0),(0,-10010,5005)]
    p=dict(enumerate(v+q)) | {A:a,B:b}
    def facets(S):
        answer=set()
        for t in combinations(S,3):
            z={j:det(*(p[i] for i in (*t,j))) for j in S if j not in t}
            assert any(z.values())
            if min(z.values())>=0 or max(z.values())<=0:
                answer.add(frozenset(t)|{j for j,r in z.items() if not r})
        return answer
    V=set(range(-2,4))
    assert len(facets(V))==8
    for k in range(3):
        old=facets(V)
        visible=set()
        for f in old:
            t=tuple(sorted(f)[:3])
            w=next(iter(V-f))
            if det(*(p[i]for i in (*t,w)))*det(*(p[i]for i in (*t,k+4)))<0:
                visible.add(f)
        assert visible=={frozenset((z,k,k+1))for z in (A,B)}
        V=V|{4+k}
    F=facets(V)
    assert len(F)==13 and [s for s in F if len(s)>3]==[frozenset({A,0,3,4})]
    width,open_order=path(a,b,v,range(3))
    cost,cycle=solve(a,b,v,range(3))
    assert cost==1
    rows={side(i,i+1):[cell(z,i,i+1,i+4) for z in (A,B)] for i in range(3)}
    def expand(order,closed):
        full=[]
        for i,u in enumerate(order):
            if len(u)==4:
                full.append(u)
                continue
            r=rows[u]
            if i or closed:
                from_a=order[i-1][0]==A
            else:
                from_a=order[i+1][0]==B
            full.extend(r if from_a else r[::-1])
        assert len(full)==len(set(full))==len(order)+3
        assert all(len(set(t)&set(u))==3 for t,u in zip(full,full[1:]+full[:int(closed)]))
        assert all(det(*(p[i]for i in t)) for t in full)
        print("Cycle" if closed else "Path", " ".join("".join("AB0123456"[i+2] for i in t)for t in full))
    expand(open_order,False)
    expand(cycle,True)


def controls():
    v=[r+(z,) for r,z in zip(base,(-1,-1,-1,1,0,0))]
    a,b=(0,0,-4),(0,0,4)
    assert solve(a,b,v,range(6)) is None
    assert all(solve(a,b,v,set(range(6))-{i})[0]==2 for i in range(6))
    width,order=path(a,b,v,range(6))
    assert width is None and len(order)==14
    c,cycle=solve(a,b,v,range(5))
    for test in (cycle[:-1],cycle[:1]+cycle,cycle[:2]+cycle[3:4]+cycle[2:3]+cycle[4:]):
        try:
            check_cycle(dict(enumerate(v))|{A:a,B:b},6,{(i,i+1)for i in range(5)},test)
        except AssertionError:
            continue
        raise AssertionError("Accepted a corrupted cycle")
    print("Hexagon and three negative tests passed.")


if __name__=='__main__':
    controls()
    square()
    for n in range(3,11):
        example([i**3 for i in range(n)],range(n),None if n<5 else (2*n-2)//3)
    example([0]*7,range(3),None)
    example([0]*7,(0,4),0)
    example([0,0,0,1,0],range(1,5),None)
    example([0,0,0,1,0,0,0],range(6),4)
    example([0,0,0,1,0,0,0,0,0],range(9),6)
    example([0,0,0,1,0,0,-1,0,0],range(9),6)
    example([i**3 for i in range(12)],range(12),7)
    example([0,0,0,1]+[0]*8,range(12),8)
