"""Independent replay of heisenberg-c5-xor.json using directed edge parity."""
from pathlib import Path
from collections import deque, Counter
import json

def times(a,b):
    r=0
    for _ in range(2):
        if b&1:r^=a
        b>>=1;a<<=1
        if a&4:a^=7
    return r
def dot(a,b):
    return times(a[0],b[0])^times(a[1],b[1])
def matrix(v):return tuple((v>>i)&3 for i in (0,2,4,6))
def mm(a,b):
    return tuple(dot(a[i:i+2],(b[j],b[j+2])) for i in (0,2) for j in (0,1))
def xor(a,b):return tuple(x^y for x,y in zip(a,b))
def det(a):return times(a[0],a[3])^times(a[1],a[2])
def cocycle(a,b):
    d=times(a[0],b[3])^times(a[2],b[1]);x=times(2,d)
    return x^times(x,x)
def mult(x,y):
    a,h,r=x;b,k,s=y
    hb=mm(h,b)
    return xor(a,hb),mm(h,k),r^s^cocycle(a,hb)
def elt(v,h,t):return matrix(v),matrix(h),t
identity=elt(0,65,0); goal=elt(65,65,0)
generators=[goal,elt(0,69,0),elt(0,45,0)]
words={identity:()};queue=deque([identity])
while queue:
    x=queue.popleft()
    for j,g in enumerate(generators):
        y=mult(x,g)
        if y not in words:words[y]=words[x]+(j,);queue.append(y)
assert len(words)==30720
k=mult(generators[1],generators[2]);K=[identity]
while (x:=mult(K[-1],k))!=identity:K.append(x)
assert len(K)==5
def coset(x):return min(mult(k,x) for k in K)
orig=coset(identity);positions={orig:0};vertices=[orig];steps=[]
for x in vertices:
    nxt=[]
    for g in generators:
        y=coset(mult(x,g))
        if y not in positions:positions[y]=len(vertices);vertices.append(y)
        nxt.append(positions[y])
    steps.append(nxt)
assert len(vertices)==6144
odd=set()
def count_path(i,x):
    origin=i
    for j in words[x]*4:
        edge=(i,j)
        if edge in odd:odd.remove(edge)
        else:odd.add(edge)
        i=steps[i][j]
    assert i==origin
records=json.loads(Path(__file__).with_name('heisenberg-c5-xor.json').read_text())
counts=Counter()
count_path(0,goal)
for typ,i,z,h,t in records:
    x=elt(z,h,t);square=mult(x,x)
    assert mult(square,square)==identity
    if typ=='fixed':
        assert x==goal
        count_path(0,goal)
    else:
        assert typ=='bad' and (h!=65 or det(matrix(z))==0)
    count_path(i,x);counts[typ]+=1
assert not odd

# Verify the small-field incidences used in the symbolic argument: all
# rank-one matrices lift as squares of bad elements, and all perpendicular
# spaces contain a pair of symplectic product one.
squares={mult(x,x)[0] for x in words if x[1]!=matrix(65)
         and mult(mult(x,x),mult(x,x))==identity}
M=[matrix(i) for i in range(256)]
assert all(v in squares for v in M if det(v)==0)
def polar(v,w):return cocycle(v,w)^cocycle(w,v)
for x in M:
    perp=[v for v in M if polar(v,x)==0]
    assert any(polar(a,b) for a in perp for b in perp)
assert all((times(2,times(d,d)) in (1,2))==(d in (1,2)) for d in range(4))
print('Independent raw-edge replay passed;',dict(counts),'odd edges',len(odd))
print('Checked rank-one square witnesses and perpendicular hyperbolic pairs.')
