"""A sharp finite orbit. Construct darts from the oriented icosahedron."""
from collections import Counter
import json

def base_faces():
    # Poles 0 and 11. Two staggered 5-cycles with a triangular belt.
    a=lambda i:1+i%5
    b=lambda i:6+i%5
    for i in range(5):
        yield (0,a(i),a(i+1))
        yield (a(i+1),a(i),b(i))
        yield (b(i),a(i),b(i-1))
        yield (11,b(i),b(i-1))

def rotations(t):
    a,b,c=t
    return ((a,b,c),(b,c,a),(c,a,b))

def require(flag):
    if not flag:
        raise ValueError("invalid dart certificate")

def triangles():
    F=list(base_faces())
    arcs=[(i,j) for f in F for i,j,k in rotations(f)]
    require(len(set(arcs))==len(arcs)==60 and all((j,i) in arcs for i,j in arcs))
    n={e:i+12 for i,e in enumerate(sorted(arcs))}
    # Each oriented icosahedron face supplies a triangle of normal vertices.
    for i,j,k in F:
        yield (n[i,j],n[j,k],n[k,i])
        for u,v,w in rotations((i,j,k)):
            yield (n[v,w],n[u,v],v)
    # A central edge pair on each old edge completes the two stars.
    for i,j in sorted(arcs):
        yield (n[i,j],n[j,i],j)

def certificate():
    T=list(triangles())
    require(len(T)==140 and len(set(tuple(sorted(t)) for t in T))==140)
    left={}
    for face in T:
        require(len(set(face))==3)
        for i,j,k in rotations(face):
            require((i,j) not in left)
            left[i,j]=k
    D=set(left)
    require(len(D)==420 and D=={(j,i) for i,j in D})
    S=lambda e:(e[1],e[0])
    R=lambda e:(e[0],left[S(e)])
    def iterate(f,x,k):
        for _ in range(k):
            x=f(x)
        return x
    degree=Counter(i for i,j in D)
    require(Counter(degree.values())=={5:60,10:12})
    require({R(e) for e in D}==D and {S(e) for e in D}==D)
    for e in D:
        require(S(S(e))==e and iterate(R,e,10)==e)
        require(iterate(lambda x:R(S(x)),e,3)==e)
        require(iterate(R,e,5)==e or iterate(R,S(e),5)==S(e))
        require(len({iterate(R,e,j) for j in range(10)})==degree[e[0]])
    front={min(D)}
    while True:
        new=front|{R(e) for e in front}|{S(e) for e in front}
        if new==front:
            break
        front=new
    require(front==D)
    return dict(darts=len(D),vertices=len(degree),edges=len(D)//2,triangles=len(T),
                degree_five=60,degree_ten=12,component=len(front))

if __name__=='__main__':
    print(json.dumps(certificate(),indent=2))
