from audit import *
from itertools import permutations
def fixture(t=0):
    P={"A":(100,0,0), "B":(0,100,0), "C":(0,0,100),
       "a":(-100,0,0), "b":(0,-100,0), "c":(0,0,-100),
       "U":(40,40,40),"V":(-40,-40,-40)}
    E={}
    for i,(e,(f,g)) in enumerate(PAIRS.items()):
        w="W" if e=="BC" else str(i)
        E[e]=w
        P[w]=tuple(52*(("ABC"[j] in e)-("abc"[j] in e)) for j in range(3))
    P["W"]=(t,52,52)
    return P,E

def run(t):
    P,E=fixture(t)
    D={}
    q=["UABC","ABCb","ABbc","BCab","Babc","Vabc"]
    for e,(f,g) in PAIRS.items():
        w=E[e]
        q += [w+f,w+g]
        for h in (f,g):
            for x in e:
                tri=key(w+h.replace(x,""))
                sides=[det(P,tri+y) for y in P if y not in tri]
                assert min(sides)>0 or max(sides)<0,(t,e,tri,sides)
                D[tri]=1 if min(sides)>0 else -1
    assert len(D)==24
    def check(z):
        k=defaultdict(list)
        for v in z:
            assert det(P,v)!=0
            for f in sub(v,3):
                s=det(P,f+next(j for j in v if j not in f))
                k[f].append((s>0)-(s<0))
        assert {f:s[0]for f,s in k.items()if len(s)==1}==D
        assert all(len(s)==1 or sorted(s)==[-1,1]for s in k.values())
        assert sum(abs(det(P,u))for u in z)==sum(abs(det(P,f+"A")) for f in D if "A" not in f)
    check(q)
    if t>=0:
        assert pierce(P,"WA","BCU")
        flip=("UABC","WUBC","WA")
        route="WBCa WABC ABCb AC WACU WABU AB ABbc bc Vabc ab BCab Babc ac".split()
    else:
        assert pierce(P,"Wb","BCa")
        flip=("BCab","WBCa","Wb")
        route="WBCU WBCb ABCb AC UABC AB ABbc bc Vabc ab WCab WBab Babc ac".split()
    a,b,edge=flip
    face=set(a)&set(b)
    qq=sorted({key(j)for j in q}-{key(a),key(b)} | {key(e+edge)for e in sub(face,2)})
    check(qq)
    order=[]
    for v in route:
        if len(v)==4:
            order.append(key(v))
        else:
            pairs=sorted([key(E[v]+f)for f in PAIRS[v]],key=lambda p:-len(set(p)&set(order[-1])))
            order+=pairs
    assert sorted(order)==qq
    assert all(len(set(t)&set(u))==3 for t,u in zip(order,order[1:]))
    print("x",t,"length",len(order),*order)
if __name__=="__main__":
    for test in (-1,0,1):
        run(test)
