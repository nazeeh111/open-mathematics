"""A family with bounded backward incidence, many disjoint triangles
and arbitrarily long arcs. Checks the building blocks and finite samples.
"""
from itertools import combinations

if not __debug__:
    raise RuntimeError("Enable Python assertions")

Q = list(range(11))
STEP = (1,3,4,5,9)
EXIT = (0,1,2)


def check_block():
    def arc(i,j):
        return (j-i)%11 in STEP
    rows = [sum(1<<j for j in Q if arc(i,j)) for i in Q]
    assert all(arc(i,j)!=arc(j,i) for i,j in combinations(Q,2))
    assert all(sum(arc(i,k) and arc(k,j) for k in Q)==2
               for i in Q for j in Q if arc(i,j))
    assert all(sum(arc(i,j) for j in EXIT)==1 for i in EXIT)
    assert all(any(0<(rows[i]&u)<u for i in Q if not u>>i&1)
               for u in range(1,2047) if u.bit_count()>=2)
    # Extend a proposed order. Adding r last creates a triangle of
    # backward steps exactly if two earlier letters beaten by r are inverted.
    # Rotate to put 0 first. Here the order is read from high to low.
    levels = [0]*12
    def grow(word,unused):
        levels[len(word)] += 1
        for r in unused:
            w = [i for i in word if arc(r,i)]
            if all(arc(i,j) for i,j in combinations(w,2)):
                grow(word+[r],unused-{r})
    grow([0],set(Q)-{0})
    assert levels[11]==0
    print("block",*rows)
    print("backward-triangle-free prefixes",*levels[1:])


def graph(m):
    assert m>=4
    def beat(i,j):
        x,u = divmod(i,11)
        y,v = divmod(j,11)
        if x==y:
            return (v-u)%11 in STEP
        # Blocks occur in usual top-to-bottom order.
        if x<y:
            return not beat(j,i)
        return (x==y+1 or (x,y)==(m-1,0)) and (v-u)%11 in EXIT
    return [sum(1<<j for j in range(11*m) if beat(i,j)) for i in range(11*m)]


def test(m):
    g=graph(m)
    n=len(g)
    assert n==11*m
    full=(1<<n)-1
    assert min(row.bit_count() for row in g)>=8 and max(row.bit_count() for row in g)<=n-9
    back=[]
    for i,j in combinations(range(n),2):
        assert (g[i]>>j ^ g[j]>>i)&1
        if g[j]>>i&1:
            back.append((i,j))
            i,j=j,i
        assert g[i] & (full ^ g[j] ^ (1<<j))
    # Check primeness directly by closing every pair under distinguishers.
    for i,j in combinations(range(n),2):
        used=1<<i
        stack=1<<j
        while stack and used!=full:
            t=stack & -stack
            used |= t
            stack = (stack | (g[t.bit_length()-1]^g[i])) & ~used
        assert used==full
    deg=[0]*n
    diff=[0]*(n+1)
    for i,j in back:
        deg[i]+=1
        deg[j]+=1
        diff[i]+=1
        diff[j]-=1
    current=peak=0
    for x in diff:
        current+=x
        peak=max(current,peak)
    assert max(deg)<=16 and peak<=3*33+55
    print("blocks",m,"order",n,"backward degree",max(deg),"cut",peak,
          "longest",max(j-i for i,j in back),"end links",sum(
              i<11 and j>=n-11 for i,j in back))


if __name__=="__main__":
    check_block()
    for m in (4,5,8,12):
        test(m)
