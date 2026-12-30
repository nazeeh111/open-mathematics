"""Base certificates for partial marked sides of a bipyramid.

No numerical geometric tolerances and no nonstandard dependencies.
"""
from itertools import combinations, product, permutations
from collections import Counter
from functools import lru_cache

if not __debug__:
    raise RuntimeError("Do not disable assertions")

A, B = -2, -1


def subsets(v,n):
    return list(combinations(v,n))


def read(name):
    return tuple('AB0123456789'.index(c)-2 for c in name)


def show(row):
    return "".join("AB0123456789"[i+2] for i in row)


def boundary(v):
    return {v[:i]+v[i+1:]:1-2*(i%2) for i in range(len(v))}


@lru_cache(None)
def links(vertices):
    if len(vertices)<3:
        return (frozenset(),)
    return tuple(left | right | {(vertices[0],v,vertices[-1])}
                 for i,v in enumerate(vertices[1:-1],1)
                 for left in links(vertices[:i+1]) for right in links(vertices[i:]))


def edge(m,i):
    return {i,(i+1)%m}


def contacts(mesh,m,marks):
    forced=[]
    for i in marks:
        a,b=([t for t in mesh if edge(m,i)|{p}<=set(t)] for p in (A,B))
        assert len(a)==len(b)==1
        forced.append(frozenset((a[0],b[0])))
    return forced


def route(mesh,m,marks):
    # No equal forced pairs occur in an irreducible piece on >=4 vertices.
    N=len(mesh)
    idx={v:i for i,v in enumerate(mesh)}
    fixed=[set() for _ in mesh]
    for ed in contacts(mesh,m,marks):
        i,j=map(idx.get,ed)
        if i in fixed[j]:
            return False
        fixed[i].add(j)
        fixed[j].add(i)
    allowed=[set(j for j,u in enumerate(mesh) if len(set(u)&set(v))==3)|fixed[i]
             for i,v in enumerate(mesh)]
    if any(len(f)>2 or len(e)<2 for f,e in zip(fixed,allowed)):
        return False

    @lru_cache(None)
    def go(prev,i,remain,first):
        if not remain:
            return (0 in allowed[i] and fixed[i]<={prev,0} and
                    fixed[0]<={first,i})
        return any(go(i,j,remain-{j},first) for j in allowed[i]&remain
                   if fixed[i]<={prev,j})
    return any(go(0,j,frozenset(range(1,N))-{j},j) for j in allowed[0])


def validate(m,marks,recipe,labels):
    # Infer both pole triangulations from the order.  Check each five-point
    # exchange on the B side, allowing the indicated rim cells in any order.
    seq=tuple(read(v) for v in labels.split())
    assert len(seq)==len(set(seq))
    recipe={read(s[1:]):1 if s[0]=='+' else -1 for s in recipe.split()}
    assert {v for v in seq if v[0]>=0}==set(recipe)
    T,U=(frozenset(t[1:]for t in seq if t[0]==p)for p in (A,B))
    assert T in links(tuple(range(m))) and U in links(tuple(range(m)))

    def succeeds(order):
        V=T
        for q in order:
            a,b,c,d=q
            old={(a,b,c),(a,c,d)}
            new={(a,b,d),(b,c,d)}
            if recipe[q]<0:
                old,new=new,old
            if not (old<=V and not V&new):
                return False
            V=(V-old)|new
        return V==U
    history=next(p for p in permutations(recipe) if succeeds(p))
    # Use every external interval exactly once. All remaining steps cross
    # a true triangle. The order is cyclic, including the last-to-first step.
    steps=[frozenset(pair)for pair in zip(seq,seq[1:]+seq[:1])]
    for pair in contacts(seq,m,range(marks)):
        steps.remove(pair)
    assert all(len(set(a)&set(b))==3 for a,b in steps)
    print(m,marks,'flip order',*(('+'if recipe[f]>0 else '-')+show(f)for f in history))


def base_cases():
    validate(4,3,'+0123','A023 B123 A012 B013 0123')
    validate(5,4,'+0134 +1234','A013 B014 0134 1234 B124 A123 B234 A034')
    validate(5,5,'+0134 +1234','A013 B014 A034 B234 A123 B124 1234 0134')
    validate(5,4,'+0123 +0134','A023 B123 A012 B014 B134 A034 0134 0123')
    validate(5,5,'+0123 +0134','A023 B123 A012 B014 A034 B134 0134 0123')
    validate(6,6,'+0125 +0235 -2345',
             'A023 B234 A345 B245 2345 0235 0125 B125 A012 B015 A035')
    validate(7,6,'+0136 +1236 -2345 -2356',
             'A013 B016 0136 1236 B126 A123 B234 A345 B245 2345 2356 B256 A356 A036')


def candidate_signs(m):
    # Necessary conditions only. No construction history is imposed.
    # Both pole links must be polygon triangulations without a common
    # diagonal. Every internal rim face must occur twice with opposite signs.
    v=tuple(range(m))
    all_edges={tuple(sorted(edge(m,j))) for j in v}
    pieces=links(v)
    diags={t:{e for f in t for e in subsets(f,2)}-all_edges for t in pieces}
    choices=subsets(subsets(v,4),m-3)
    faces={q:boundary(q) for q in subsets(v,4)}
    candidates=[]
    for ts in choices:
        hit=Counter(f for t in ts for f in faces[t])
        if not all(c<=2 for c in hit.values()):
            continue
        singles=frozenset(f for f,c in hit.items()if c==1)
        if len(singles)!=2*(m-2):
            continue
        for T in pieces:
            if not T<=singles: continue
            U=singles-T
            if U not in diags or (diags[T]&diags[U]):continue
            for signs in product((-1,1),repeat=len(ts)):
                if not all(sum(faces[t].get(f,0)*s for t,s in zip(ts,signs))
                           ==int(f in U)-int(f in T) for f in hit):continue
                M=tuple((A,)+q for q in sorted(T))+tuple((B,)+q for q in sorted(U))+ts
                candidates.append((M,dict(zip(ts,signs))))
    return candidates


def no_shortcut():
    for m,marks in ((4,4),(5,4),(6,6)):
        cand=candidate_signs(m)
        wins=[D for C,D in cand if route(C,m,range(marks))]
        print(m,marks,'oriented candidates',len(cand),'successful',len(wins))
        if m==4:
            assert not wins
        if m==5:
            assert wins and all(read('0134')in D for D in wins)
        if m==6:
            def four(i):
                q=tuple((i+j)%m for j in range(4))
                return tuple(sorted(q)),(-1)**sum(a>b for a,b in combinations(q,2))
            def forces(D,i):
                a,x=four(i)
                b,y=four(i+3)
                return a in D and b in D and x*D[a]==y*D[b]
            assert wins and all(any(forces(D,i) for i in range(3))for D in wins)


if __name__=='__main__':
    base_cases()
    no_shortcut()
