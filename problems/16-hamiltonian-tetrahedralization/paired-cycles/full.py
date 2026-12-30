"""Finite steps of the full-mark obstruction proof. Python 3.10+.

Uses H and the five-point sign rules from the companion nonagon.py.
"""
from itertools import combinations, product
from nonagon import H, check, packet_words, works


def coord(sequence):
    return tuple(sorted(sequence)), (-1)**sum(i>j for i,j in combinations(sequence,2))


def shift9(i,q):
    return coord(tuple((i+j)%9 for j in q))


def orbit(p):
    return min(t[i:]+t[:i] for s in (p,tuple(-x for x in p))
               for t in (s,s[::-1]) for i in range(9))


def nine():
    check(6,H)
    packets = packet_words(5)
    avoided = [w for w in packet_words(6) if not works(w,6,[H])]
    assert len(packets)==21 and len(avoided)==199
    prefixes={(w[0,1,2,3],w[1,2,3,4],w[2,3,4,5]) for w in avoided}

    # In any failing nonagon, each six-window avoids H unless the
    # complementary pentagon is flat. Consecutive double zeros test flatness.
    def possible(p):
        s=p+p
        return all(s[i+5:i+7]==(0,0) or s[i:i+3] in prefixes for i in range(9))

    roots={orbit(p)for p in product((0,1,-1),repeat=9)if any(p) and possible(p)}
    assert len(roots)==39
    rules=[]
    for five in combinations(range(9),5):
        rules.append((tuple(combinations(five,4)),
                      [tuple(w[q] for q in combinations(range(5),4)) for w in packets]))
    local=[]
    for i in range(9):
        sites=list(combinations(range(6),4))
        ids=[shift9(i,q)[0]for q in sites]
        rows=[tuple(w[q]*shift9(i,q)[1]for q in sites)for w in avoided]
        local.append((ids,rows))

    def propagate(p):
        domain={q:{-1,0,1}for q in combinations(range(9),4)}
        tests=rules.copy()
        s=p+p
        for i in range(9):
            q,e=shift9(i,range(4))
            domain[q]={e*p[i]}
            if s[i+5:i+7]!=(0,0):
                tests.append(local[i])
        change=True
        while change:
            change=False
            reduced=[]
            for ids,rows in tests:
                live=[row for row in rows if all(v in domain[q] for q,v in zip(ids,row))]
                if not live:return None
                for q,col in zip(ids,zip(*live)):
                    if set(col)!=domain[q]:
                        domain[q]=set(col)
                        change=True
                if len(live)>1:
                    reduced.append((ids,live))
            tests=reduced
        return domain

    survivors=0
    print("Nonagon H-only test:",len(roots),"initial cyclic sign patterns")
    for p in sorted(roots):
        d=propagate(p)
        if d is None:continue
        survivors+=1
        def height(i):
            q,e=coord((1,2,3,i))
            return {e*v for v in d[q]}
        assert height(4)==height(5)=={0}
        assert height(0)=={1}
        assert all(height(i)<={0,(-1)**(9-i)} for i in (6,7,8))
        print("".join("0+-"[v]for v in p),*(str(height(i))for i in (6,7,8,0)))
    assert survivors==4


def arc(n,i,k):
    return frozenset((i+a)%n for a in range(k))


def supports(n):
    # Local obstruction types, including the empty support for a flat
    # complement. Each nonempty support specifies exactly which consecutive
    # four-brackets must be nonzero.
    yield frozenset()
    for i in range(n):
        for r in range(1,5):
            for X in combinations(arc(n,i,4),r):
                yield frozenset(X)
        for j in range(i+3,n,3):
            yield frozenset((i,j))


def planes(n,expected):
    # In the complement of the pentagon i,...,i+4 the surviving vertices
    # start at i+4 and end at i. Exactly n-6 old four-windows remain.
    table={}
    for x in supports(n-3):
        row=tuple(bool(arc(n-3,j,4)&x) for j in range(n-6))
        table.setdefault(row,set()).add(x)
    shifted=[]
    for i in range(n):
        cols={}
        V=arc(n,i+4,n-3)
        for row,choices in table.items():
            cols[row]=set()
            for x in choices:
                out=frozenset((i+4+j)%n for j in x)
                cols[row].add((V-out,out))
        shifted.append(cols)

    def compatible(opt1,opt2):
        a,b=opt1
        c,d=opt2
        # Three common labels identify the same plane. If so, labels on
        # that plane in one restriction cannot be off it in the other.
        return len(a&c)<3 or not ((a&d)|(b&c))

    def agree(P):
        while all(P):
            old=sum(map(len,P))
            for i,opts in enumerate(P):
                P[i]={x for x in opts if all(any(compatible(x,y)for y in D)for D in P)}
            if old==sum(map(len,P)):
                return True
        return False

    tried=survived=0
    for p in product((False,True),repeat=n):
        if not any(p) or any(p[i:]+p[:i]<p for i in range(1,n)):
            continue
        s=p+p
        possibilities=[]
        for i in range(n):
            if s[i] or s[i+1]:
                row=s[i+4:i+n-2]
                opts=shifted[i].get(row)
                if not opts:break
                possibilities.append(opts)
        else:
            tried+=1
            if not agree(possibilities):continue
            survived+=1
            # Join two complementary polygons only if EVERY remaining pair
            # of local choices has three shared planar labels.
            R=range(len(possibilities))
            adj={i:{j for j in R if all(len(x&y)>=3
                    for x,_ in possibilities[i] for y,_ in possibilities[j])}for i in R}
            seen={0}
            for _ in R:
                seen.update(set.union(*(adj[i] for i in seen)))
            assert len(seen)==len(R)
    print(n,"vertices:",tried,"binary masks before consistency,",
          survived,"left, all plane graphs connected")
    assert (tried,survived)==expected


if __name__=="__main__":
    nine()
    planes(12,(17,13))
    planes(15,(16,13))
