"""Independent integer and binary controls for rectangles with an odd side."""
if not __debug__:
    raise RuntimeError('Run with assertions enabled.')

from collections import defaultdict
from itertools import combinations, product

# Binary polynomials stored as bit masks.
def mul(a, b):
    p = 0
    while a:
        if a & 1:
            p ^= b
        b <<= 1
        a >>= 1
    return p

def rem(a, f):
    while a.bit_length() >= f.bit_length():
        a ^= f << (a.bit_length() - f.bit_length())
    return a

def gcd(a, b):
    while b:
        a, b = b, rem(a, b)
    return a

def rev(z, width):
    assert z.bit_length() <= width
    return int(f'{z:0{width}b}'[::-1], 2)

def sites(z):
    while z:
        low = z & -z
        yield low.bit_length() - 1
        z ^= low

def lag_groups(d, q):
    groups = defaultdict(list)
    for i, j in combinations(range(d*q), 2):
        groups[(j//q - i//q, j%q - i%q)].append((i, j))
    return list(groups.values())

def signature(A, groups):
    return tuple(sum(A[i]*A[j] for i, j in terms) for terms in groups)

def raw(d, q):
    groups = lag_groups(d, q)
    table = defaultdict(list)
    for rest in product((1, -1), repeat=d*q-1):
        A = (1,) + rest
        table[signature(A, groups)].append(A)
    out = [(A, B) for sig in table for A in table[sig]
           for B in table.get(tuple(-v for v in sig), ())]
    print('raw first signs +1, ordered:', (d,q), len(out))
    return out

def support(A, d, q):
    return [sum((abs(A[x*q+y]) & 1) << y for y in range(q)) for x in range(d)]

# Test division by 2 over Z in an actual quotient ring. Remainders are
# padded to the original rectangle, including reversal for the product.
def residue(A, d, q, axis, f):
    out = list(A)
    width, other = (d, q) if axis == 0 else (q, d)
    n = f.bit_length() - 1
    for u in range(other):
        ids = [v*q+u if axis == 0 else u*q+v for v in range(width)]
        for v in range(width-1, n-1, -1):
            z = out[ids[v]]
            for k in sites(f):
                out[ids[v-n+k]] -= z
    return out

def half_norm(P, Z, d, q, axis, f):
    assert rev(f, f.bit_length()) == f
    D, Q = 2*d-1, 2*q-1
    delta = [0]*(D*Q)
    delta[(d-1)*Q+q-1] = -d*q//4
    for row in (P,Z):
        v = residue(row, d, q, axis, f)
        assert all(t % 2 == 0 for t in v)
        for a,t in enumerate(v):
            for b,u in enumerate(reversed(v)):
                delta[(a//q+b//q)*Q+a%q+b%q] += (t//2)*(u//2)
    assert not any(residue(delta,D,Q,axis,f))

def real(X,Y,d,q,factors):
    assert all(abs(z)==1 for z in X+Y)
    groups = lag_groups(d,q)
    assert all(a+b==0 for a,b in zip(signature(X,groups), signature(Y,groups)))
    for flip in (0,1):
        B = Y[::-1] if flip else Y
        P = [(x+y)//2 for x,y in zip(X,B)]
        Z = [(x-y)//2 for x,y in zip(X,B)][::-1]
        assert all(abs(p)==abs(z) for p,z in zip(P,Z))
        E = [(p+z)//2 for p,z in zip(P,Z)]
        F = [(p-z)//2 for p,z in zip(P,Z)]
        assert all(a+b==0 for a,b in zip(signature(E,groups),signature(F,groups)))
        assert sum(x*x for x in E+F) == d*q//2
        assert parity([support(E,d,q),support(F,d,q)])[0]
        for axis,f in list(factors):
            if all(z%2==0 for z in residue(P,d,q,axis,f)):
                half_norm(P,Z,d,q,axis,f)
                factors.remove((axis,f))
    assert not factors

# Work directly on U,V and signs. At each positive vector lag the
# number of unequal-sign edges must be half the number of edges.
def parity(sets, brute=False):
    sums = defaultdict(list)
    nv = 0
    for columns in sets:
        pts = [(i,j) for i,a in enumerate(columns) for j in sites(a)]
        for u,v in combinations(range(len(pts)),2):
            x,y = pts[u]
            a,b = pts[v]
            sums[(a-x,b-y)].append((1 << (nv+u)) | (1 << (nv+v)))
        nv += len(pts)
    if brute:
        use = [(1,0), (2,1), (1,-1)]
        assert [len(sums[k]) for k in use] == [6,2,2]
        odd_vertices = 0
        for k in use:
            for edge in sums[k]:
                odd_vertices ^= edge
        assert odd_vertices == 0
        exact = sum(all(sum((s & e).bit_count()%2 for e in edges)*2 == len(edges)
                        for edges in sums.values()) for s in range(1<<nv))
        print('full integer assignments:', 1<<nv, 'survive:', exact)
        assert exact == 0
    # Each witness encodes a sum of original lag equations giving 0=1.
    table, rows = {}, []
    for k,(lag,edges) in enumerate(sums.items()):
        assert len(edges)%2 == 0
        r = len(edges)//2 % 2
        for edge in edges:
            r ^= edge << 1
        rows.append(r)
        w = 1 << k
        while r > 1:
            i = r.bit_length()
            if i not in table:
                table[i] = (r,w)
                break
            t,z = table[i]
            r,w = r^t,w^z
        if r == 1:
            chk = 0
            for t in sites(w):
                chk ^= rows[t]
            assert chk == 1
            keys = list(sums)
            return False, [keys[t] for t in sites(w)]
    return True, []

def poly2(A,B):
    z = [0]*(len(A)+len(B)-1)
    for i,a in enumerate(A):
        for j,b in enumerate(B):
            z[i+j] ^= mul(a,b)
    return z

def eval_at(a,z,f):
    out = 0
    for i in range(a.bit_length()-1,-1,-1):
        out = rem(mul(out,z),f) ^ ((a>>i)&1)
    return out

def powers(z,n,f):
    out = [1]
    for _ in range(n-1):
        out.append(rem(mul(out[-1],z),f))
    assert rem(mul(out[-1],z),f)==1 and len(set(out))==n
    return out

f6 = 0b1000011
units = powers(2,63,f6)

def root_tests(b,G):
    d, g = len(b), G.bit_length()-1
    c = d//2
    if d==49:
        # x^21+x^7+1 has roots of order 49 since x^7 has order 7.
        # ord_49(2)=21, so a degree 21 factor is already irreducible.
        f = (1<<21)+(1<<7)+1
        assert next(k for k in range(1,50) if pow(2,k,49)==1)==21
        roots = powers(2,49,f)[1:]
    else:
        f = f6
        roots = units[63//d::63//d]
    js = {}
    for a in roots:
        p = powers(a,d,f) if d in (3,7) else [1]
        while len(p)<d:
            p.append(rem(mul(p[-1],a),f))
        v = [0]*(g+1)
        for i,z in enumerate(b):
            for j in sites(z):
                v[j] ^= p[i]
        if len([u for u in v if u])==1 and p[c] in v:
            js[a] = v.index(p[c])
    for a,j in js.items():
        assert js[rem(mul(a,a),f)]==j
        inv = next(r for r in roots if rem(mul(a,r),f)==1)
        assert js[inv]==g-j
    beta = [z for z in units if eval_at(G,z,f6)==0]
    good = []
    for z in beta:
        v = [eval_at(t,z,f6) for t in b]
        if sum(u!=0 for u in v)==1:
            if len(js)==d-1:
                assert v[c]!=0
                assert all(eval_at(1<<j,z,f6)==v[c] for j in js.values())
            good.append(z)
    return len(js),len(good),len(beta),sorted(set(js.values()))

def check(q,G,C,R,b,brute=False):
    d, K, g = len(b), (1<<q)-1, G.bit_length()-1
    A = mul(G,C)
    assert mul(G,R)==K and gcd(C,R)==1 and C^rev(C,q-g)==R
    assert A^rev(A,q)==K
    assert all(z^rev(t,g+1)==G for z,t in zip(b,reversed(b)))
    S = [A]*d
    T = [mul(R,z) for z in b]
    assert all(z^rev(t,q)==K for z,t in zip(T,reversed(T)))
    V = [A&t for t in T]
    U = [A^v for v in V]
    assert V==[mul(C,z) for z in b]
    assert poly2(S,T)==poly2([K]*d,V)
    assert [z.bit_count()%2 for z in b] == [int(i==d//2) for i in range(d)]
    roots = root_tests(b,G)
    result,witness = parity([U,V],brute)
    if brute:
        assert roots[:3] == (6,1,1)
        print('0=1 from vector lags:',witness)
    return roots,result

def orbit(a,d):
    out = set()
    while a not in out:
        out.add(a)
        a = (2*a)%d
    return {t if t<=d//2 else t-d for t in out}

def trials(d,q,C):
    c = d//2
    g = 1 if q==4 else q//2
    G = 1+(1<<g)
    R = 5 if q==4 else (1<<g)-1
    choices = (product(*[(i,-i) for i in range(1,c+1)]) if d!=49 else
               (orbit(a,d)|orbit(b,d) for a,b in product((1,-1),(7,-7))))
    total = xpass = ypass = feasible = 0
    for W in choices:
        b = [1 if i==0 else G if i in W else 0 for i in range(-c,c+1)]
        roots,ok = check(q,G,C,R,b,d==7 and q==4 and set(W)=={1,2,-3})
        total += 1
        xpass += roots[0]==d-1
        ypass += roots[1]==roots[2]
        feasible += ok
        if roots[0]==d-1:
            assert not ok
    print('binomial', (d,q),'tested, x pass, y pass, mod4 feasible:',
          total,xpass,ypass,feasible)

if __name__=='__main__':
    good4 = raw(1,4)
    assert not raw(3,4)
    pairs = raw(1,10)
    for X,Y in good4:
        real(X,Y,1,4,[(1,3)])
    for X,Y in pairs:
        real(X+Y,X+tuple(-v for v in Y),2,10,[(0,3),(1,3),(1,31)])
        P = [(x+y)//2 for x,y in zip(X,Y)]
        Z = [(x-y)//2 for x,y in zip(X,Y)][::-1]
        F,E = P+[0]*10,[0]*10+Z
        p = [e+f for e,f in zip(E,F)]
        z = [e-f for e,f in zip(E,F)][::-1]
        xx,yy = [a+b for a,b in zip(p,z)],[a-b for a,b in zip(p,z)]
        real(xx,yy,1,20,[(1,3),(1,31)])
    print('actual array reductions and lifted quotient identities passed')
    for d,q,C in [(3,4,1),(7,4,1),(9,4,1),(7,12,11),(49,12,11),(7,36,767)]:
        trials(d,q,C)
    # Nonbinomial G. Vary j, retaining all mirror and product identities.
    for j,Q in [(0,18),(1,17)]:
        b = [Q^(1<<j) if i==0 else Q^(1<<j)^(1<<(9-j)) if i in {1,2,-3}
             else Q for i in range(-3,4)]
        roots,ok = check(12,819,1,5,b)
        print('nonbinomial (7,12), j:', j, 'x pass, y pass, y total, shifts:',
              roots,'mod4 feasible:',ok)
        assert roots[:3]==(6,3-2*j,3) and not ok
