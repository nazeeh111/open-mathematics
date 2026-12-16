"""Check directed moves and their inverses in an ordered sum of directed triangles.

The full tournament is specified by a rule. Only the indicated words are
counted. All coordinates below are doubled except where noted explicitly.
"""
from collections import Counter
from itertools import combinations
from math import log, sqrt

if not __debug__:
    raise SystemExit('Enable Python assertions')

K, b = 8, 3
H = 32*K*b
d = 12*8*H
W = 2*d
A, B = d//2, d+d//2
x, w = 0, 1
pivots = (B, A, A+H//4, B-H//2, 0, W, A+d//2, B-3*H//4)
M = d//(12*H)
# Edges among pivots are in increasing coordinate order with these exceptions.
arcs = {(0,6),(0,1),(0,7),(0,2),(7,2),(7,1),(3,2),(3,6),(6,1),
        (2,4),(5,3),(3,1),(1,4),(5,0),(2,1)}
assert all(pivots[i] > pivots[j] for i,j in arcs)
assert d >= 1152*K*sqrt(b*(b+log(10*K))) and M == 8
assert len(set(pivots)) == K and all(r%3 == 0 for r in pivots)
assert max(pivots[i]-pivots[j] for i,j in arcs if (i,j)!=(x,w)) <= d-H//4


def block(v):
    return (v-K)//3 if v >= K else -v-1


def p(v):
    return pivots[v]*2 if v<K else block(v)*6+3


def edge(i,j):
    if i==j:
        return False
    if i<K and j<K:
        return (i,j) in arcs or (p(i)<p(j) and (j,i) not in arcs)
    if block(i) == block(j):
        return (j-i)%3 == 1
    return p(i)<p(j)


def belongs(e,level):
    r=level*H
    return any(p(e[1])<=2*(lo+r) and 2*(hi-r)<=p(e[0])
               for lo,hi in ((A,A+d//3),(B-d//3,B)))


def links(C):
    return tuple(zip(C,C[1:]+C[:1]))


def valid(C):
    assert len(C)>=3 and len(set(C))==len(C)
    assert all(edge(i,j) for i,j in links(C))


def rotate(C,a):
    i=C.index(a)
    return C[i:]+C[:i]


def gap_words(C):
    D={}
    for v in rotate(C,min(C)):
        if v<K:
            start=v
            D[v]=[]
        else:
            D[start].append(v)
    return D


def take(C,choices):
    # choices is a list of connections in their intended order. Each
    # connection is specified only by its selected marks.
    old=gap_words(C)
    protected={block(u) for l in old.values() if l for u in [l[0],l[-1]]}
    used=set()
    moved=[]
    origin={}
    for marks in choices:
        assert len(marks)>=2 and all(p(a)<p(c) for a,c in zip(marks,marks[1:]))
        pieces=[]
        for a in marks:
            i=block(a)
            assert a>=K and i not in used|protected
            used.add(i)
            fragment=(a,)
            for y,l in old.items():
                if a in l:
                    r=tuple(v for v in l if block(v)==i)
                    fragment=r[:r.index(a)+1] if a==marks[-1] else r[r.index(a):]
                    origin[i]=y
            pieces.append(fragment)
        moved.append(tuple(pieces))
    dropped={v for group in moved for part in group for v in part}
    return tuple(v for v in C if v not in dropped),moved,origin


def restore(C,moved,origin):
    data=gap_words(C)
    for group in moved:
        for j,part in enumerate(group):
            i=block(part[0])
            if i not in origin:
                assert len(part)==1
                continue
            g=data[origin[i]]
            # Suffixes go after a surviving portion, prefixes before it.
            idx=sum(block(v)<i or (j<len(group)-1 and block(v)==i) for v in g)
            g[idx:idx]=part
    return tuple(v for a,l in data.items() for v in (a,*l))


def flatten(group):
    return sum(group,())


def pull(word,num,back=False):
    if back:
        pieces,rest=pull(word[::-1],num)
        return tuple(u[::-1] for u in pieces[::-1]),rest[::-1]
    pieces=[]
    for _ in range(num):
        assert word and word[0]>=K
        j=1
        while j<len(word) and block(word[j])==block(word[0]):
            j+=1
        pieces.append(word[:j])
        word=word[j:]
    return tuple(pieces),word


def check(C,short,groups,where):
    assert restore(short,groups,where)==rotate(C,min(C))
    stats['restores']+=1
    for group in groups:
        stats['vertices moved']+=len(flatten(group))
        stats['pieces over one vertex']+=sum(len(part)>1 for part in group)


stats=Counter()
# The orders within the sampled runs wrap around their triangles.
def triple(label):
    r=K+3*(label//3)
    return r+2,r,r+1


# A long gap from pivot 4 to 5. Two inner triples straddle the
# midpoint. The first and last triples are protected.
bands=[A+d*j//48 for j in [1,2,3,4,5,7,22,26,34,37,38,40,42,43]]
gap=sum((triple(v) for v in bands),())
maskA=(1,2,3,4)
maskB=(9,10,11,12)


def marks(indices,shift):
    return tuple(triple(bands[i])[shift] for i in indices)


def trial_input(C,choices):
    assert C[0]==x and C[-1]==w and len(set(C))==len(C)
    assert all(edge(a,b) for a,b in zip(C,C[1:]))
    u,v=C[1],C[-2]
    short,moved,where=take(C,choices)
    assert all(block(a) not in [block(r) for r in (x,w,u,v)] for g in choices for a in g)
    if p(u)>=p(w)+2*H and p(v)<=p(x)-2*H:
        L,R=map(flatten,moved)
        out=(x,w)+L+short[1:-1]+R
        valid(out)
        t=rotate(out,x)
        L,t=pull(t[2:],2)
        R,t=pull(t,2,True)
        check(C,(x,)+t+(w,),[L,R],where)
        stats['common' if u==v else 'good']+=1
        return
    first=p(u)<p(w)+2*H
    kept=(x,u) if first else (v,w)
    assert all(belongs(kept,j) for j in range(1,M+1))
    out=short+flatten(moved[0])
    valid(out)
    assert kept in links(out)
    s=len(moved[0])
    if first:
        t=rotate(out,kept[0])
        L,t=pull(t,s,True)
    else:
        t=rotate(out,kept[1])
        L,t=pull(t[1:]+t[:1],s)
    assert (t[0],t[-1])==(x,w)
    check(C,t,[L],where)
    stats['direct' if len(C)==2 else 'first' if first else 'last']+=1


def bridge_positions(out):
    # A candidate is located by a crossing of the midpoint and a
    # choice of one of the three joins. Enumerate the corresponding triples.
    idx={}
    c=A+B
    for i,v in enumerate(out):
        if out[(i+1)%len(out)]<K or block(v)==block(out[(i+1)%len(out)]):
            continue
        t=rotate(out,v)[1:]
        try:
            pieces,rest=pull(t,2)
        except AssertionError:
            continue
        if not rest or p(v)>c or p(rest[0])<=c:
            continue
        a,b=pieces
        joins=((v,a[0]),(a[-1],b[0]),(b[-1],rest[0]))
        for j,(l,r) in enumerate(joins):
            if p(l)<=c<p(r):
                assert (l,r,j) not in idx
                idx[l,r,j]=(v,rest[0],pieces)
    assert len(idx)<=6*K
    return set(idx.values())


def reinsert(C,branch,choices):
    valid(C)
    assert any(belongs(e,M) for e in links(C)) and not any(belongs(e,0) for e in links(C))
    short,moved,where=take(C,choices)
    words=list(map(flatten,moved))
    if branch=='both':
        t=rotate(short,x)
        i=t.index(w)
        P=t[1:i]
        tail=t[i:]+(x,)
        s,h=next((a,r) for a,r in zip(tail,tail[1:]) if p(a)<=A+B<p(r))
        assert (s,h) in links(C)
        cut=tail.index(h)
        out=(x,)+tail[:cut]+words[0]+P+words[1]+tail[cut:-1]
        valid(out)
        allowed=bridge_positions(out)
        assert (s,P[0],moved[0]) in allowed and (P[-1],h,moved[1]) in allowed
        i,j=out.index(s),out.index(h) or len(out)
        L,t=pull(out[i+1:j],2)
        R,U=pull(t,2,True)
        restored=(x,)+U+out[1:i+1]+out[j:]
        check(C,restored,[L,R],where)
        stats['s=w']+=int(s==w)
        stats['h=x']+=int(h==x)
    elif branch=='neither':
        c=2*A+d//3  # midpoint of left window, doubled
        s,h=next((a,r) for a,r in links(C) if p(a)<=c<p(r))
        assert (s,h) in links(short)
        t=rotate(short,h)
        out=(x,w)+words[1]+t+words[0]
        valid(out)
        R,t=pull(out[2:],2)
        L,t=pull(t,2,True)
        check(C,t,[L,R],where)
    else:
        add=words[0]
        if branch=='tail':
            out=(x,w)+add+rotate(short,x)[1:]
            valid(out)
            L,t=pull(out[2:],2)
            check(C,(x,)+t,[L],where)
        else:
            out=(x,w)+rotate(short,w)[1:]+add
            valid(out)
            L,t=pull(out[2:],2,True)
            check(C,(w,)+t,[L],where)
    stats[branch]+=1


if __name__=='__main__':
    # With one pivot per occupied cut of the ordered triangles, all
    # consecutive groups are forward. The three indicated jumps
    # together return from the final pivot to the first.
    assert all(r%3==0 for r in pivots)
    assert {(5,0),(0,1),(1,4)}<=arcs
    for a,b1 in combinations(maskA,2):
        for c,d1 in combinations(maskB,2):
            for shift in range(3):
                L=marks((a,b1),shift)
                R=marks((c,d1),2-shift)
                trial_input((0,7,2,4)+gap+(5,3,6,1),[L,R])
                trial_input((0,6,1),[L,R])
                trial_input((0,2,4)+gap+(5,3,1),[L+R])
                trial_input((0,7,2,4)+gap+(5,3,1),[L+R])
                trial_input((0,1),[L+R])
                reinsert((0,7,3,2,1,4)+gap+(5,),'both',[R,L])
                reinsert((0,7,3,2,1,5),'both',[R,L])
                reinsert((0,7,3,2,1,4),'both',[R,L])
                reinsert((4,)+gap+(5,3,2),'neither',[R,L])
                reinsert((0,7,3,2,4)+gap+(5,),'tail',[R])
                reinsert((1,4)+gap+(5,3,2),'head',[L])
    assert all(stats[k] for k in ('first','last','good','common','direct','both',
                                  'head','tail','neither','s=w','h=x','pieces over one vertex'))
    print('vertices',W+K,'triangles in ordered remainder',W//3,
          'pivots',K,'maximizer',x,w,'span',d,'stages',M)
    for key,v in sorted(stats.items()):
        print(key,v)
