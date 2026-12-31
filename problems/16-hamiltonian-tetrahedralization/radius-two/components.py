"""An independent check by merging connected components. Python 3.10+.

Cells of a triangulated quadrilateral are represented only by their
guaranteed passages. A label is assigned to each seam segment. A cover
is a matching, and composition computes components in the union of the
matching edges. Components disjoint from the outer boundary are rejected.
Only the standard library is used.
"""
from itertools import combinations, product
from collections import Counter
from functools import lru_cache

def norm(edges):return tuple(sorted(tuple(sorted(e)) for e in edges))
def plain(n):return frozenset((e,)for e in combinations(range(n),2))
def decode(s):return frozenset(norm(zip(w[::2],w[1::2]))for w in (tuple(map(int,line))for line in s.split()))
def rename(word,names):return norm((names[a],names[b])for a,b in word)
def rot(st,names):return frozenset(rename(w,names)for w in st)
def pretty(st):return ' '.join('|'.join('%s%s'%e for e in w) or '-' for w in sorted(st))

tri=plain(3)
wheel=plain(4)|decode("0123 0312") # contacts numbered cyclically here
F=plain(4)|decode("0123 0213") # X-patch numbering
A=decode("02 03 12 13 0123")
Z=decode('01 23 0123')|{()}
L=decode("23 24 34 0123 0124 0134")
mirror=(1,0,3,2,4)
# Alphabet of all nonempty noncrossing partial matchings of {0,..,4}
# when cyclic order is 0,2,4,3,1.
Y=plain(5)
for a,b,c,d in combinations([0,2,4,3,1],4):
    Y=Y|{norm([(a,b),(c,d)]),norm([(a,d),(b,c)])}
assert len(Y)==20 and L<=Y

def combine(boundary,*fragments):
    allnames=sum((list(m) for m,key in fragments),[])
    deg=Counter(allnames)
    assert {i for i,d in deg.items() if d==1}==set(range(boundary))
    assert all(1<=d<=2 for d in deg.values())
    incident=[]
    for m,alphabet in fragments:
        choices=[]
        for word in alphabet:
            translated=rename(word,m)
            parity=0
            for pair in translated:
                for i in pair:
                    if i>=boundary:parity^=1<<i
            choices.append((word,translated,parity))
        incident.append(choices)
    table=[]
    for config in product(*incident):
        parity=0
        for _,_,p in config:parity^=p
        if parity:continue
        parts=[]
        for _,translated,_ in config:
            for a,b in translated:
                site={a,b}
                for part in parts[:]:
                    if site&part:
                        parts.remove(part)
                        site.update(part)
                parts.append(site)
        groups=[part&set(range(boundary))for part in parts]
        if any(len(t)!=2 for t in groups):continue
        result=norm(groups)
        if boundary==4:assert result in F or result==()
        else:assert result in Y
        table.append((tuple(word for word,_,_ in config),result))
    @lru_cache(maxsize=None)
    def out(*masks):
        assert len(masks)==len(fragments)
        return frozenset(r for ws,r in table if all(w in st for w,st in zip(ws,masks)))
    return out

# Generate the two small leaves without importing their profiles.
XA=combine(4,((0,1,4),tri),((2,3,4),tri))
YL=combine(5,((2,3,4),tri),((0,1),[(),((0,1),)]))
assert XA(tri,tri)==A
assert YL(tri,frozenset([(),((0,1),)]))==L

# Rim concatenation of X and X. A,A permits the full wheel separately.
XX=combine(4,((0,4,2,5),F),((4,1,5,3),F))
assert all(XX(i,j)==F for i,j in [(A,F),(F,A),(F,F)])
assert rot(wheel,[0,1,3,2])==F

# Parent y,z, pivot v. Internal seams 5..10 correspond to
# pc, vc, yv, pd, vd, vz. The last triangle uses yv,vz,yz.
C=combine(5,((0,5,2,6,7),Y),((5,8,6,9),Z|F),((8,1,9,3,10),Y),((7,10,4),tri))
# Both leaves, middle A: only pab outside v's wheel.
ear=combine(5,((0,1,5),tri),((2,5,3,4),wheel))(tri,wheel)
# First side auxiliary. A parent with leaf on the left, no width in the
# middle, and a child with its own left leaf permits an additional wheel.
# Its four cyclic sides are ya, aw, wz, zy.
second=combine(5,((2,5,6,4),wheel),((0,7,5,8),Z|F),((7,1,8,3,6),Y))
# No intermediate green neighbor at r, triangle ary is taken out.
XY=combine(4,((0,7,5,8),Z|F),((7,1,8,3,6),Y),((2,5,6),tri))
# Removing a degree-four red ear leaves X,Y,X, including wires at either end.
XYX=combine(5,((0,5,2,6),Z|F),((5,7,6,8,4),Y),((7,1,8,3),Z|F))

empty=frozenset()
leaf=(L,empty,empty)
X=[Z,A,F]
def grow(left,n,right):
    a,b,c=left
    d,e,f=right
    base=C(a,n,d,tri)
    choose=base
    if left==leaf and right==leaf and n==A:choose=choose|ear
    if left==leaf and n==Z:choose=choose|e
    if right==leaf and n==Z:choose=choose|rot(c,mirror)
    first=second(wheel,n,d) if left==leaf else empty
    other=second(wheel,n,rot(a,mirror)) if right==leaf else empty
    return (choose,first,other)

def closure():
    # We keep possible width categories 0,1,2 (2 means at least two)
    # independently of the path masks. A leaf is always recognizable.
    states={leaf:{0}}
    previous=0
    while True:
        snapshot={s:v.copy() for s,v in states.items()}
        for i,s,j in product(snapshot,range(3),snapshot):
            if i==j==leaf and s==0:continue
            w=grow(i,X[s],j)
            assert w!=leaf
            dest=states.setdefault(w,set())
            for a,b in product(snapshot[i],snapshot[j]):
                dest.add(min(2,a+b+s))
        total=sum(map(len,states.values()))
        print('height saturation',len(states),total,flush=True)
        if total==previous:break
        previous=total
        assert total<=2500
    assert all((rot(p,mirror),r,l) in states for p,l,r in states)
    return states

def verify(states):
    counts=Counter()
    assert len(states)==22
    assert all(len(widths)==1 for widths in states.values())
    assert sum(len(w) for w in states.values())==22
    assert len({s[0] for s in states})==15
    assert len({s[1:] for s in states})==9
    for left,n,right in product(states,X,states):
        if left==right==leaf and n==Z:continue
        body=grow(left,n,right)
        assert body in states
        if left!=leaf and right!=leaf:assert body[0]==Y
        counts['productions']+=1
        for i,t in enumerate(X):
            width=max(states[body])+i
            assert XY(t,body[0],tri)==(A if width==1 else F)
            if i==0 and left==leaf:
                counts['also checked, degree-three corner']+=1
            else:counts['rooted X tests']+=1
    assert counts['productions']==1451 and counts['rooted X tests']==4288
    assert counts['also checked, degree-three corner']==65
    buckets=Counter()
    tested=0
    for i,j,y in product(range(3),range(3),states):
        if i==j==0 and y==leaf:continue
        options=XYX(X[i],y[0],X[j])
        good=sum(len(k)==1 and k[0][0]<2<=k[0][1]for k in options)
        assert good>0
        buckets[good]+=1
    for y,w in states.items():
        for i in range(3):
            if i+max(w)<2:continue
            tested+=1
            assert XY(X[i],y[0],tri)==F,(i,w,pretty(y[0]),pretty(XY(X[i],y[0],tri)))
    assert tested==61 and sum(buckets.values())==197
    print('Y states',len(states),dict(counts))
    print('distinct X tests of width at least two',tested)
    print('upper-to-lower choices',dict(sorted(buckets.items())))
    for (q,r,s),widths in states.items():
        if next(iter(widths))==1:assert XY(Z,q,tri)==A

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions must be enabled')
    verify(closure())
