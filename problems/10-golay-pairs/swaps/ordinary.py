"""Independent full-row checks for the one-change theorem.

Run with python3 -B ordinary.py. No project imports or inputs.
The only data copied from the manuscript are its four words and the example.
The mod-8 test uses variables for all 2p original signs. The mod-16 systems
for deriving the transfer use finite differences of the *ordinary* signed
lag sums in both rows. The state engine works with reachable vectors and
intersects hyperplanes before projecting, without eliminating equation rows.
"""

from hashlib import sha256
from math import gcd

if not __debug__:
    raise RuntimeError("Assertions must be enabled")

WORDS = {
    3: ("0000 1001 0111", "000. 1.1"),
    11: ("0000 0011 0111 0001 1010 1001 0101 1000 1001 0011 1111",
         "0000 0011 0111 0001 101. 1001 0... ..1"),
}
WORDS = {d: (a.replace(" ", ""), b.replace(" ", "")) for d, (a, b) in WORDS.items()}


def bits(length):
    return (1 << length) - 1


def sites(word, letter):
    return sum(1 << i for i, a in enumerate(word) if a == letter)


def occupied(p, d):
    assert 1 <= d < 2*p and d % 2
    a = (2*p-1-d) // 2
    return bits(p) ^ (1 << a) ^ (1 << (2*p-1-a))


def predicted(p, d):
    return (d == 3 and p % 12 == 5) or (d == 11 and p % 44 == 25)


def corr(x, y, n, lag):
    """Signed ordinary lag sum, using negative bits of each *full* row."""
    mask = bits(n-lag)
    return 2*(n-lag - ((x ^ (x >> lag)) & mask).bit_count()
              - ((y ^ (y >> lag)) & mask).bit_count())


def literal(x, y, n):
    X, Y = [[1-2*((z >> i) & 1) for i in range(n)] for z in (x, y)]
    return [sum(X[i]*X[i+s] + Y[i]*Y[i+s] for i in range(n-s))
            for s in range(1, n)]


def mod8_system(p, d):
    """The agreement mask determines Y; X still has 2p free bits."""
    n = 2*p
    different = bits(n) ^ occupied(p, d)
    for s in range(1, n):
        constant = corr(0, different, n, s)
        assert constant % 4 == 0
        # Flipping either endpoint changes the ordinary sum by 4 mod 8
        # precisely when the products of X and Y at these endpoints agree.
        visible = bits(n-s) & ~(different ^ (different >> s))
        yield (visible ^ (visible << s)), (constant // 4) & 1


def solve(rows):
    """One solution, with the free bits set to zero, and the rank."""
    table = {}
    for mask, rhs in rows:
        while mask:
            h = mask.bit_length()-1
            if h not in table:
                table[h] = mask, rhs
                break
            mask ^= table[h][0]
            rhs ^= table[h][1]
        else:
            if rhs:
                return None, None
    x = 0
    for h in sorted(table):
        a, b = table[h]
        x |= (b ^ ((a & x).bit_count() & 1)) << h
    return x, len(table)


def check_ordinary():
    x = sites("--+++++-++", "-")
    y = sites("--+-+-++--", "-")
    assert bits(10) ^ x ^ y == occupied(5, 3)
    assert literal(x, y, 10) == [0]*9
    # Exhaustive X, with Y forced, includes negative controls on either side
    # of the surviving displacement and a positive d=1 outside the proof.
    for p in [3, 5, 7]:
        for d in range(1, 2*p, 2):
            n = 2*p
            eq = list(mod8_system(p, d))
            sums = [0]*4
            for x in range(1 << n):
                y = x ^ occupied(p, d) ^ bits(n)
                values = [corr(x, y, n, s) for s in range(1, n)]
                if x in (0, 1, bits(n)//3, bits(n)):
                    assert literal(x, y, n) == values
                assert (all(v % 8 == 0 for v in values)
                        == all((a & x).bit_count() % 2 == b for a,b in eq))
                for j, modulus in enumerate([8,16,32]):
                    sums[j] += all(v % modulus == 0 for v in values)
                sums[-1] += not any(values)
            assert sums[2] == sums[3]
            assert bool(sums[2]) == (p == 5 and d in (1, 3))
            if p == 5:
                print("Exhaustive p=5, d=%d counts at 8,16,32,exact:" % d, sums)
    n_supports = 0
    admitted = []
    for p in range(3, 130, 2):
        for d in range(3, 2*p, 2):
            n_supports += 1
            x, rank = solve(mod8_system(p, d))
            assert (x is not None) == predicted(p, d), (d, p)
            if x is not None:
                assert rank == p-1
                y = x ^ occupied(p, d) ^ bits(2*p)
                assert all(v % 8 == 0 for v in literal(x, y, 2*p))
                W, Z = WORDS[d]
                string = W*((p-len(Z)+d//2+1)//len(W))+Z
                colors = {int(c) ^ ((x>>j) & 1) ^ ((x>>(2*p-1-j)) & 1)
                          for j,c in enumerate(string) if c in '01'}
                assert len(colors) == 1
                admitted.append((d,p))
    print("All", n_supports, "supports for odd 3<=p<=129, d>1. Mod 8:", admitted)


def reduce_poly(P, M):
    while P.bit_length() >= M.bit_length():
        P ^= M << (P.bit_length()-M.bit_length())
    return P


def solve_cyclic(S, d):
    """Solve S*R = z^d by polynomial Euclid, unimodular row operations."""
    M = 1 + (1 << (2*d))
    a, b, x, y = S, M, 1 << d, 0
    while b:
        if a.bit_length() < b.bit_length():
            a,b,x,y = b,a,y,x
        e = a.bit_length()-b.bit_length()
        a ^= b << e
        x ^= y << e
        if a == 0:
            a,b,x,y = b,0,y,x
    assert a == 1
    return reduce_poly(x, M)


def check_residues():
    retained = []
    total = 0
    for d in range(3, 130, 2):
        r = d//2
        # A complete interval of p residues modulo 4d. Include all odd d
        # from the finite test and a range crossing the analytic threshold.
        for p in range(4*d+1, 8*d, 4):
            if gcd(p, d) != 1:
                continue
            total += 1
            u = pow(p, -1, 2*d)
            R = solve_cyclic(occupied(p,d), d)
            G = [0] + [(R >> (2*d-h)) & 1 for h in range(1, d)]
            t = (p*u-1)//(2*d)
            assert (t - (u-1)//2) % 2 == 0
            def indicators(q):
                # Count the literal lists in the text by their residues.
                odds = [0]*d
                for i in range(1, 2*q, 2):
                    odds[i % d] ^= 1
                A = [(d-h*q) % (2*d) < q for h in range(d)]
                B = [odds[(r+1-h)*q % d] for h in range(d)]
                return A, B
            A, B = indicators(u)
            assert G[1:] == [(A[h]+B[h]+t) % 2 for h in range(1,d)]
            if not any(G[1:r]) and sum(G[r:]) % 2 == 0:
                retained.append((d,u,p % (4*d)))
            if d > 25:
                v = min(u, 2*d-u)
                X,Y = indicators(v)
                assert all((X[h] ^ Y[h] ^ (u>d) ^ (t&1)) == G[h] for h in range(1,r))
                assert sum(X[1:r]) == (v+1)//4
                delta = (v-1)//2 - sum(Y[1:r])
                assert delta in [0, 1] and (not delta or 3*v >= d)
    assert retained == [(3,5,5),(11,15,25)]
    print("Polynomial Euclid for", total, "units over odd 3<=d<=129. Survivors (d,u,p mod 4d):", retained)


def check_words():
    def product(a, b):
        out = 0
        for j in range(b.bit_length()):
            if b >> j & 1:
                out ^= a << j
        return out
    def reverse(a, length):
        return int(format(a, "0%db" % length)[::-1], 2)
    for d, (W, Z) in WORDS.items():
        w, t = len(W), len(Z)
        assert t < w and w == 4*d and set(W) == set("01")
        assert sites(Z,"0") | sites(Z,"1") == occupied(t-d//2-1,d)
        cross = center = 0
        for c in "01":
            a, z = sites(W,c), sites(Z,c)
            b = a ^ z ^ (z << w)
            cross ^= product(b, reverse(a,w))
            center ^= product(a, reverse(a,w+t)) ^ product(b, reverse(b,w+t))
        assert cross == 0 and center == (1<<(t-1)) ^ (1<<(2*w+t-1))
    print("Both concatenation identities and the two endpoint supports hold.")



def reverse(a, n):
    return int(format(a, "0%db" % n)[::-1], 2)


def original_equations(d, k, finite_difference=False):
    """Compute ordinary mod-16 affine constraints. Y is always forced by S.

    Baseline X is + on S. Its reflected entry is (-1)**letter, as
    determined by mod 8. Flipping one sign variable flips both entries
    of its mirror pair in X and Y. Measure the derivative in units of 8.
    """
    W, Z = WORDS[d]
    w = len(W)
    word = W*k+Z
    p = len(word)-1-d//2
    n = 2*p
    S = occupied(p,d)
    assert S == sites(word, "0") | sites(word, "1")
    X = reverse(sites(word, "1"), n)
    Y = X ^ (bits(n) ^ S)
    flips = [(i,(1<<i)|(1<<(n-1-i))) for i in range(len(word)) if S>>i & 1]
    assert len(flips) == p and sum(f for i,f in flips) == bits(n)
    eq = [(0,0)]
    for s in range(1,n):
        base = corr(X,Y,n,s)
        assert base % 8 == 0
        # Independent vector computation at the level of the original rows.
        # Each valid edge has +/-2 weight and a reflected valid counterpart.
        # At i in S the parity of its signed incidence after dividing by two
        # is its own degree plus the number of negative incident mirror edges.
        raw_x, raw_y = X ^ (X >> s), Y ^ (Y >> s)
        valid = bits(n-s) & ~(raw_x ^ raw_y)
        negative = valid & raw_x
        assert not ((negative | (negative << s)) & S)
        odd = (valid ^ (valid << s) ^ reverse(negative ^ (negative << s),n)) & S
        if finite_difference:
            derivative = 0
            for i, f in flips:
                delta = corr(X^f,Y^f,n,s) - base
                assert delta % 8 == 0
                derivative |= ((delta//8) % 2) << i
            assert derivative == odd
            odd = derivative
        eq.append((odd,(base//8) % 2))
    assert all(r == (0,0) for r in eq[len(word):])
    eq.extend([(0,0)]*max(0,(k+1)*w+1-len(eq)))
    # Test a nonsingleton assignment against the equations and integer lags.
    a = int("1001110"*(n//7+1),2) & S
    shifted = a ^ reverse(a,n)
    for s,(row,b) in enumerate(eq[1:n],1):
        value = corr(X^shifted,Y^shifted,n,s)
        assert value % 8 == 0 and (value//8)%2 == (b ^ ((a & row).bit_count() & 1))
    branches = []
    if k:
        s = k*w+(6 if d==11 else 0)
        coeff = {}
        def at(i):
            return i if S>>i&1 else n-1-i
        for i in range(n-s):
            a, b = sorted([at(i),at(i+s)])
            for z in (X,Y):
                sign = 1-2*(((z>>i)^(z>>(i+s))) & 1)
                coeff[a,b] = coeff.get((a,b),0)+sign
        edges = sorted(pair for pair,val in coeff.items() if val)
        assert all(coeff[i,j] == 4 for i,j in edges)
        lowends = [2,8,9,10] if d==11 else [0,1,2,4]
        assert edges == [(a,a+s) for a in lowends]
        products = [(1<<i) ^ (1<<j) for i,j in edges]
        branches = [(products[0]^other,1) for other in products[1:]]
    return eq, branches, (n, X, Y)


def check_finite(d, k, eq, branches, baseline):
    n, X, Y = baseline
    a, rank = solve(eq)
    if a is not None:
        flipped = a ^ reverse(a,n)
        x, y = X ^ flipped, Y ^ flipped
        vals = [corr(x,y,n,s) for s in range(1,n)]
        assert all(v % 16 == 0 for v in vals)
        if k:
            w = len(WORDS[d][0])
            s = k*w+(6 if d==11 else 0)
            assert abs(vals[s-1]) == 16
            if (d,k) in [(3,1),(11,11)]:
                print("Mod 16 witness d =",d,"p =",n//2,"lag",s,"sum",vals[s-1])
                assert literal(x,y,n) == vals
                if d == 3:
                    for row in (x,y):
                        print("".join("-" if row>>i&1 else "+" for i in range(n)))
        if k <= 1:
            assert vals == literal(x,y,n)
    if k == 0:
        assert (a is not None) == (d == 3)
    elif a is not None:
        assert all(solve(eq+[r])[0] is None for r in branches)
    return a is not None


def diff(eq, w, j):
    return [(a^c,b^f) for (a,b),(c,f) in zip(eq[j*w+1:(j+1)*w+1],eq[(j+1)*w+1:(j+2)*w+1])]


def init_eq(eq, w, k):
    return diff(eq,w,0) + eq[(k-1)*w+1:(k+1)*w+1]


def inner_eq(eq, w, k, j):
    return diff(eq,w,j) + diff(eq,w,k-1-j)


def first(k):
    return [0,k-1,1,k-2,k]


def inside(k, j):
    return [j-1,k-j,j,k-j-1,j+1,k-j-2]


def localize(rows, indices, w):
    """Change coordinates once, at a nonoverlapping interior sample."""
    allowed = sum(bits(w) << (j*w) for j in indices)
    assert len(indices) == len(set(indices))
    out = []
    for a,b in rows:
        assert not (a & ~allowed)
        out.append((b << (6*w)) | sum(((a >> (j*w)) & bits(w)) << (i*w)
                                      for i,j in enumerate(indices)))
    return out


def expand(rows, indices, w):
    result = []
    for r in rows:
        a = 0
        for i,j in enumerate(indices):
            a ^= ((r >> (i*w)) & bits(w)) << (j*w)
        result.append((a,r >> (6*w)))
    return result


def basis(vectors):
    """Canonical basis of an attainable vector space. Top bit homogenizes."""
    piv = {}
    for v in vectors:
        for h in sorted(piv,reverse=True):
            if v >> h & 1:
                v ^= piv[h]
        if not v:
            continue
        h = v.bit_length()-1
        for k,u in piv.items():
            if u >> h & 1:
                piv[k] = u ^ v
        piv[h] = v
    return tuple(sorted(piv.values()))


def restrict(vectors, constraints):
    """Intersect with one hyperplane at a time by pairing odd vectors."""
    vs = list(vectors)
    for r in constraints:
        odd = 0
        rest = []
        for v in vs:
            if (r & v).bit_count() & 1:
                if not odd:
                    odd = v
                    continue
                v ^= odd
            rest.append(v)
        vs = rest
    return vs


def states(w, border, transition):
    """Compute reachable (x,y) assignments, using a separate affine bit H."""
    H = 1 << (6*w)
    clip = bits(4*w)
    V = restrict([1<<i for i in range(5*w)]+[H],border)
    R = basis(v & (clip|H) for v in V)
    seen = {}
    trace = []
    def swap(x):
        return ((x & bits(w)) << w) | ((x >> w) & bits(w))
    def any_point(vs):
        return any(v & H for v in vs)
    while R not in seen:
        assert len(seen) < 100
        seen[R] = len(seen)
        # Directly form generator images for both center conditions.
        # Even: test 0 in the affine image y plus sigma x.
        even = basis(((v>> (2*w)) & bits(2*w)) ^ swap(v) ^ (v&H) for v in R)
        # Odd: append z=sigma x to every reachable vector and impose
        # the full transition and equality of both central copies.
        odd = restrict([v | (swap(v) << (4*w)) for v in R],
                       transition + [(1 << (2*w+i)) | (1 << (3*w+i)) for i in range(w)])
        rank = 4*w+1-len(R) if any_point(R) else None
        trace.append((rank,H in even,any_point(odd)))
        extension = list(R) + [1<<i for i in range(4*w,6*w)]
        next_vectors = restrict(extension,transition)
        R = basis(((v>>(2*w)) & clip) | (v&H) for v in next_vectors)
    digest = sha256(repr(tuple(seen.keys())).encode("ascii")).hexdigest()[:16]
    return (seen[R],len(seen)),trace,digest



def check_transfer(d):
    w = len(WORDS[d][0])
    k0,j0 = 10,3
    eq, branches, base = original_equations(d,k0,True)
    border = localize(init_eq(eq,w,k0),first(k0),w)
    comparisons = localize(branches,first(k0),w)
    T = localize(inner_eq(eq,w,k0,j0),inside(k0,j0),w)
    assert len(T) == 2*w
    for j, c in enumerate(comparisons,2):
        cycle, trace, digest = states(w,border+[c],T)
        expected_cycle = (1,2) if d==3 else (2,26)
        expected_ranks = [22,21] if d==3 else [88]*26
        assert cycle == expected_cycle
        assert [rank for rank,even,odd in trace] == expected_ranks
        assert not any(even or odd for rank,even,odd in trace)
        print("width", w, "branch", j, "cycle", cycle, "codimensions", sorted(set(expected_ranks)),
              "closures 0 /", 2*len(trace), "state digest", digest)
    # Discriminating control: remove the unequal-product condition. Any
    # reachable center must now agree with solving *all* mod-16 lags.
    unforced, control, dig = states(w,border,T)
    print("width",w,"control without comparison",unforced, "closures",
          [(i,e,o) for i,(rank,e,o) in enumerate(control) if e or o], "state digest",dig)
    small = []
    tests = range(60)
    for k in tests:
        eq, branches, base = original_equations(d,k,k in (0,1,5,6,7))
        ok = check_finite(d,k,eq,branches,base)
        if ok:
            small.append(k)
        if k < 6:
            continue
        assert expand(border+comparisons,first(k),w) == init_eq(eq,w,k)+branches
        for j in range(1,k-1):
            assert expand(T,inside(k,j),w) == inner_eq(eq,w,k,j)
        index = k//2 - 1
        start, stop = unforced
        if index >= stop:
            index = start + (index-start) % (stop-start)
        assert control[index][1 + k%2] == ok
    print("width",w,"direct X,Y tests at k =",tests, "mod 16 admits k =",small if len(small) < len(tests) else "all")
    if d == 11:
        assert small == [11,25,35,49,59]
    return len(small)


if __name__ == "__main__":
    check_words()
    check_residues()
    check_ordinary()
    assert check_transfer(3) > 1
    check_transfer(11)
    print("Independent checks complete.")
