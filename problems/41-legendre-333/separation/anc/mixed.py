"""Enumerate the weight-nine half sums above a unit margin.

This program uses products of two columns, independently normalizes
the row permutations, and performs the finite-field tests by direct
trial of the first unknown. No numerical approximation is needed.
"""
from itertools import product
from functools import cache

from even import labels, even_inputs, verify

if not __debug__:
    raise RuntimeError('Enable assertions.')


def cost(x):
    return sum(map(abs,x))


def moment(x):
    return (x[1]-x[2])%3


def column_pairs():
    z = [v for v in product(range(-3,4),repeat=3) if sum(v)==0]
    return {n:[(a,b) for a,b in product(z,z)
               if cost(a+b)==n and moment(a)==moment(b)] for n in (4,6,8)}


def positive_entries(table):
    return tuple(sorted((d,c) for d,c in table if any(c)))


def representative(table):
    # Sort the three full rows (common permutation) after each dilation.
    # The first occupied noncentral column in a least table can be 1.
    x=positive_entries(table)
    choices=[]
    for i,y in x:
        if not i:
            continue
        k=pow(i,-1,37)
        a=sorted((d*k%37,c) for d,c in x)
        matrix=sorted(zip(*(c for d,c in a)))
        choices.append(tuple((d,b) for (d,c),b in zip(a,zip(*matrix))))
    assert choices
    return min(choices)


def inputs():
    totals=labels()
    pairs=column_pairs()
    assert list(map(len,pairs.values()))==[30,48,126]
    def all_tables():
        for c in product(range(-3,4),repeat=3):
            if sum(c)!=1:
                continue
            for a,b in pairs.get(9-cost(c),()):
                yield [(0,c),(1,a),(36,b)]
            if cost(c)==1:
                for a,b in pairs[4]:
                    for e,f in pairs[4]:
                        for i in range(2,19):
                            yield [(0,c),(1,a),(36,b),(i,e),(37-i,f)]
    out=set()
    for t in all_tables():
        if tuple(map(sum,zip(*(a for k,a in t)))) in totals:
            out.add(representative(t))
    assert len(out)==849
    return out


@cache
def powers(p):
    assert all(p%d for d in range(2,p) if d*d<=p)
    g=next(v for v in range(2,p) if pow(v,111,p)==1 and pow(v,37,p)!=1 and pow(v,3,p)!=1)
    return [pow(g,j,p) for j in range(111)]


def spectrum(x,center,p):
    a=powers(p)
    pos=[((37*(t-center)+75*d)%111,z) for d,c in x for t,z in enumerate(c) if z]
    def value(i):
        return sum(z*a[i*s%111] for s,z in pos)%p
    return {i:(value(i),value(-i)) for i in range(111) if i%3 and i%37}


def admissible(orbit,p,real):
    # All points require (u-a)(v-b) = 334-ab.
    # Use any two unequal points first. If the first coordinate
    # agrees but the second does not, exchange the two coordinates.
    pts=set(orbit)
    if real:
        a,b=orbit[0]
        return any(((u-a)*(u-b)+a*b-334)%p==0 for u in range(p))
    if len(pts)==1:
        return True
    if len({b for a,b in pts})==1:
        pts={(b,a) for a,b in pts}
    a,b=min(pts)
    for u in range(p):
        if u==a:
            if (334-a*b)%p!=0:
                continue
            if all(c==a for c,d in pts):
                if all((334-c*d)%p==0 for c,d in pts):
                    return True
                continue
            c,d=next((c,d) for c,d in pts if c!=a)
        else:
            c,d=a,b
        v=d+(334-c*d)*pow(u-c,-1,p)%p
        if all(((u-i)*(v-j)+i*j-334)%p==0 for i,j in pts):
            return True
    return False


def works(x,s,p,center):
    v=spectrum(x,center,p)
    seen=set()
    for i,z in v.items():
        if i in seen:
            continue
        orb={i,s*i%111,s*s*i%111}
        seen.update(orb)
        seen.update(-h%111 for h in orb)
        if not admissible([v[j] for j in orb],p,s==110):
            return False
    assert len(seen)==72
    return True


def symmetry_at_111():
    tables=inputs()
    for s in (10,73,110):
        remaining={(x,c) for x in tables for c in (range(3) if s==110 else [0])}
        stages=[len(remaining)]
        for p in (223,1777):
            remaining={(x,c) for x,c in remaining if works(x,s,p,c)}
            stages.append(len(remaining))
        print('Multiplier',s,'initial, after 223, after 1777',stages,flush=True)
        if s!=73:
            assert not remaining
        else:
            even={(x,0) for x in tables if all(dict(x)[j]==dict(x).get(-j%37) for j,v in x)}
            assert remaining==even and len(even)==len(even_inputs())==87
    return verify()


if __name__=='__main__':
    symmetry_at_111()
