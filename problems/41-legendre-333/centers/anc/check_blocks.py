"""Check the finite cases by signed integers and two field projections."""
from itertools import combinations, product

if not __debug__:
    raise RuntimeError('enable assertions')


def center_test():
    # Store twice a number as u + v*sqrt(-3).
    def values(stride, cap):
        for n in range(0, cap+1):
            for v in range(-16, 17):
                if v % stride:
                    continue
                for u in range(-26, 27):
                    if u % stride == 0 and (u-v) % 2 == 0 and u*u+3*v*v == 4*n:
                        yield n, (u, v)

    def inner(p, q):
        a, b = p
        c, d = q
        return a*c+3*b*d, a*d-b*c

    count = 0
    small = list(values(3, 166))
    units = [(n, q) for n, q in values(1, 34) if n % 3 == 1]
    for (r, x), (s, y) in product(small, repeat=2):
        if r+s < 133 or r+s >= 167:
            continue
        for n, z in units:
            if n+r+s <= 167:
                count += 1
                a, b = inner(x, y)
                c, d = inner(y, z)
                e, f = inner(z, x)
                assert (2*a-c+3*d+2*e, 2*b-d-c+2*f) != (0, 0)
    return count


def mult(a, b):
    # Coefficient products are smaller than 256, including after cyclic folding.
    v = int.from_bytes(bytes(a), 'little') * int.from_bytes(bytes(b), 'little')
    w = v.to_bytes(74, 'little')
    return tuple((w[i]+w[i+37]) % 3 for i in range(37))


def adj(a):
    return tuple(a[-i] for i in range(37))


def vector(c, data):
    v = [0]*37
    v[0] = c
    for j, t in data:
        for i in (0, 12, 24):
            v[pow(2, j+i, 37)] = t % 3
    return tuple(v)


def field(a):
    return tuple((v-a[0]) % 3 for v in a[1:])


def weights():
    # Project to the two fields using the quadratic character.
    chi = {j*j % 37 for j in range(1, 37)}
    e = [(2,)+tuple(2 if (j in chi) == sign else 1 for j in range(1, 37))
         for sign in (False, True)]
    one = (1,)+(0,)*36
    empty = (0,)*36
    assert all(field(mult(p, p)) == field(p) for p in e) and field(mult(*e)) == empty
    assert all((u+v-w) % 3 == 0 for u, v, w in zip(*e, one))

    ylist = []
    for n in (1, 2, 3):
        for sites in combinations(range(12), n):
            for signs in product((1, 2), repeat=n):
                ylist.append((3*n, vector(0, zip(sites, signs))))
    orbits = []
    for n in (1, 2):
        for sites in combinations(range(12), n):
            for signs in product((1, 2), repeat=n):
                d = vector(0, zip(sites, signs))
                assert all(field(mult(d, v)) != empty for v in e)
                orbits.append(d)
    assert len(set(orbits)) == 288
    # Keep every decimation, both signs of D and both center signs of Z.
    # Compare field projections by subtracting a constant.
    records = []
    for i, p in enumerate(e):
        other = e[1-i]
        zlist = []
        for center in (1, 2):
            for labels in product((1, 2), repeat=12):
                z = vector(center, enumerate(labels))
                if field(mult(z, p)) == empty and field(z) != empty:
                    zlist.append(z)
        assert len(zlist) == 2
        for z in zlist:
            ysurv = [(n, y) for n, y in ylist if field(mult(y, other)) in
                     (empty, field(mult(z, other)))]
            assert len(ysurv) == 2 and all(n == 9 for n, y in ysurv)
            xsurv = []
            fields = [(field(mult(y, other)), y) for _, y in ysurv]
            tried = 0
            for n, center in ((3, 1), (3, 2), (4, 0)):
                for support in combinations(range(12), n):
                    for signs in product((1, 2), repeat=n):
                        x = vector(center, zip(support, signs))
                        tried += 1
                        v = field(mult(x, other))
                        for u, y in fields:
                            if v == u:
                                xsurv.append((x, y))
            assert tried == 11440 and len(xsurv) == 46
            eligible = [d for d in orbits if mult(z, adj(d)) == mult(d, adj(z))]
            assert len(eligible) == 36
            for d in eligible:
                for x, y in xsurv:
                    assert mult(adj(d), x) != mult(adj(y), d)
            records.append((len(eligible), len(ysurv), len(xsurv)))
    assert len(records) == 4
    return records


if __name__ == '__main__':
    assert center_test() == 34344
    print('Tests at one', 34344)
    print('Unnormalized lists (D, Y, pairs)', weights())
