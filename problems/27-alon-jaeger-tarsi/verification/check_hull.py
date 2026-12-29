"""Small independent checks for the affine-hull argument and low-dimensional examples. Pure Python 3.10+."""
from itertools import combinations, combinations_with_replacement, product
from math import factorial, prod

F = tuple(range(5))
T = F[1:]
P1 = ((1, 0),) + tuple((a, 1) for a in F)


def rank(rows):
    pivots = {}
    for row in rows:
        row = list(row)
        for j, c in enumerate(row):
            if c % 5:
                if j in pivots:
                    row[:] = [(a - c*b) % 5 for a, b in zip(row, pivots[j])]
                else:
                    pivots[j] = [(a*pow(c, -1, 5)) % 5 for a in row]
                    break
    return len(pivots)


def affine_dim(points):
    return rank((1, *x) for x in points) - 1


def dot(a, x):
    return sum(c*d for c,d in zip(a,x)) % 5


def directions(n):
    for a in product(F, repeat=n):
        if next((c for c in a if c), 0) == 1:
            yield a


def small_plane():
    # Affine changes carry every proper flat to one of these two. Repeated
    # identical hyperplanes cannot occur in a containment-minimal list.
    grid = tuple(product(F, repeat=2))
    full = (1 << 25) - 1
    line = sum(1 << j for j,x in enumerate(grid) if x[1] == 0)
    point = 1
    masks = [sum(1 << j for j,x in enumerate(grid) if dot(a,x) == c)
             for a in P1 for c in F]
    checks = in_line = in_point = minimal = constants = 0
    for m in range(1,6):
        for labels in combinations(range(30), m):
            if any(i//5 == j//5 for i,j in zip(labels, labels[3:])):
                continue
            checks += 1
            allowed = full
            for i in labels:
                allowed &= ~masks[i]
            assert allowed
            if allowed & ~line:
                continue
            in_line += 1
            in_point += int(not (allowed & ~point))
            witness_masks = []
            for i in labels:
                private = full & ~line
                for j in labels:
                    if i != j:
                        private &= ~masks[j]
                assert not (private & ~masks[i])
                witness_masks.append(private)
            if all(witness_masks):
                minimal += 1
                constants += int(any(P1[i//5][0] == 0 for i in labels))
                assert m == 5
    assert in_point == 0
    print(f"Plane lists {checks}, contained in fixed line {in_line}, "
          f"minimal {minimal}, with constant groups {constants}, "
          f"contained in fixed point {in_point}")


def translated_flat():
    # Deliberately outside the density hypothesis. The minimality and kernel
    # steps should work independently of density, including constant groups.
    grid = list(product(F,repeat=4))
    core = [((1,a,0,0),(1+2*a)%5) for a in F]
    core += [((0,0,1,0),(3+c)%5) for c in T]
    padded = core + [core[0], ((0,0,0,1),0)]
    in_K = lambda x: x[1:3] == (2,3)
    def U(labels):
        return [x for x in grid if all(dot(a,x)!=c for a,c in labels)]
    assert len(U(padded)) == 16 and len(U(core)) == 20
    assert all(in_K(x) for x in U(core))
    assert rank(a for a,_ in padded) == 4 and rank(a for a,_ in core) == 3
    for i in range(len(core)):
        assert any(not in_K(x) for x in U(core[:i]+core[i+1:]))
    print("Translated flat with repeated and redundant labels, "
          "9 private witnesses verified, kernel dimension grew from 0 to 1")


def torus_quadratics():
    for n in (2, 3, 4):
        basis = [ix for d in range(3) for ix in
                 combinations_with_replacement(range(n),d)]
        values = {x: [prod(x[i] for i in ix) % 5 for ix in basis]
                  for x in product(T, repeat=n)}
        tested = 0
        for a in directions(n):
            if sum(bool(c) for c in a) < 2:
                continue
            for b in F:
                # Multiples of L by affine polynomials already give an
                # (n+1)-dimensional kernel. Test that there is nothing else.
                r = rank(row for x,row in values.items() if dot(a,x) == b)
                assert len(basis)-r == n+1, (n,a,b,r)
                tested += 1
        print(f"Quadratic torus test a={n}, affine factors {tested}, "
              f"kernel dimension {n+1}")
    # Cubics do not enjoy the same divisibility.
    g = lambda x: prod(x-i for i in (1,2,3)) % 5
    assert all(g(x) == 0 for x,y in product(T, repeat=2) if (x+y+1)%5 == 0)
    assert g(0) != 0  # (0,4) lies on the whole line x+y+1=0.


def coefficient(s):
    # Record the number of X factors, truncating above X^4.
    coeffs = [1, 0, 0, 0, 0]
    for (a,b), copies in zip(P1,s):
        for _ in range(copies):
            coeffs = [(b*v + (a*coeffs[j-1] if j else 0)) % 5
                      for j,v in enumerate(coeffs)]
    return coeffs[4]


def transpose_coefficient(s):
    def multi(a):
        return factorial(4) // prod(factorial(j) for j in a)
    result = 0
    for t in product(*(range(j+1) for j in s)):
        if sum(t) != 4:
            continue
        u = [j-i for j,i in zip(s,t)]
        result += multi(t)*multi(u)*prod(
            a**i*b**j for (a,b),i,j in zip(P1,t,u))
    return result % 5


def weighted_columns():
    subsets = [{x for x in F if (mask >> x) & 1} for mask in range(1,32)]
    for A,B in product(subsets, repeat=2):
        assert len({(x+y)%5 for x in A for y in B}) >= min(5,len(A)+len(B)-1)
    weights = list(product(range(4),repeat=6))
    supports = []
    total = 0
    for s in weights:
        if sum(s) != 8:
            continue
        total += 1
        c = coefficient(s)
        assert (transpose_coefficient(s)*prod(factorial(i) for i in s)
                - 24**2*c) % 5 == 0
        if c:
            supports.append(s)
    checked = 0
    failures = []
    for w in weights:
        if sum(w) >= 13:
            # Choose three copies in one direction and six elsewhere. At
            # least one deletion from those six has nonzero coefficient.
            t = w.index(3)
            six = [j for j,count in enumerate(w)
                   if j != t for _ in range(count)][:6]
            assert any(coefficient([3 if i==t else six.count(i)-int(i==j)
                                    for i in range(6)]) for j in six)
        if any(all(i<=j for i,j in zip(s,w)) for s in supports):
            checked += int(sum(w) >= 13)
        else:
            assert sum(w) < 13, w
            failures.append(w)
    print(f"One-dimensional subsets {len(subsets)**2} pairs. "
          f"Two-dimensional selections {total}, nonzero {len(supports)}. "
          f"All {checked} patterns of weight >=13 passed. "
          f"Largest failing weight below cutoff {max(map(sum,failures))}.")


def small_matrices():
    # Translate each input exclusion to zero. All offsets for the other
    # excluded hyperplanes are still allowed independently.
    for n in (1,2):
        rows = [x for x in product(F,repeat=n) if any(x)]
        inputs = tuple(product(T, repeat=n))
        full = (1<<len(inputs)) - 1
        masks = {(a,c):sum(1<<i for i,x in enumerate(inputs) if dot(a,x)!=c)
                 for a in rows for c in F}
        extra = [masks[a,c] for a in directions(n) for c in F]
        count = 0
        minimum = len(inputs)
        for mat in product(rows, repeat=n):
            if rank(mat) != n:
                continue
            for b in product(F,repeat=n):
                allowed = full
                for a,c in zip(mat,b):
                    allowed &= masks[a,c]
                minimum = min(minimum, min((allowed & mask).bit_count()
                                          for mask in extra))
                count += len(extra)
        assert minimum == (2,4)[n-1]
        print(f"Matrix order {n}, normalized cases {count}, minimum {minimum}")


def block_examples():
    for n in range(1,8):
        W = [x for x in product(T,repeat=n)
             if (n%2==0 or x[-1]!=1)
             and all((x[i]+x[i+1])%5 and (x[i]-x[i+1])%5
                     for i in range(0,n-1,2))]
        S = [x for x in W if (x[0]!=2 if n==1 else (x[1]-2*x[0])%5)]
        assert len(S) == (2,4,12,32,96,256,768)[n-1]
        assert affine_dim(S) == (1 if n==1 else n-1)
        print(f"Block order {n}, original {len(W)}, remaining {len(S)}, "
              f"affine dimension {affine_dim(S)}")
    # The full-rank size bound alone fails after padding by singletons.
    S = [x for x in product(F, repeat=5)
         if all(x[i]!=c for i in range(2) for c in T) and all(x[2:])]
    assert len(S) == 64 and affine_dim(S) == 3


def footprint():
    for n in range(1,8):
        box = [u for u in product(range(4), repeat=n) if sum(u)<=n+2]
        size = lambda u: prod(4-x for x in u)
        scalar = min(size(u) for u in box if sum(u)<=n+1)
        if n<5:
            assert scalar == (2,4,12,32)[n-1]
            print(f"Order {n}, scalar bound {scalar}")
            continue
        exponent = box[-n]
        target = 4**n - sum(c*4**(n-j-1) for j,c in enumerate(exponent))
        assert target == (96,224,640)[n-5]
        print(f"Order {n}, scalar bound {scalar}, descending tuple #{n} "
              f"{exponent}, generalized bound {target}")
        for a in box:
            if sum(a)>n+1 or tuple(sorted(a, reverse=True))!=a or size(a)>=target:
                continue
            second = [b for b in box if any(x>y for x,y in zip(a,b))]
            assert len(box)-len(second) < n
            gain = min(size(b) - size(map(max, a, b)) for b in second)
            assert size(a) + gain >= target
            print(f"  Initial exponent {a}, support {size(a)}, "
                  f"minimum gain {gain}")


if __name__ == "__main__":
    small_plane()
    translated_flat()
    torus_quadratics()
    weighted_columns()
    small_matrices()
    block_examples()
    footprint()
