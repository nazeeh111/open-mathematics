"""Logical Pauli and per-site qutrit two-copy test at the rank-five code."""
from itertools import product
from math import lcm
from fractions import Fraction
from five_check_code import bracket, pauli

BITS = range(8)
MASKS = range(256)
C = {pauli(a,u,v) for a,u,v in product(BITS,range(2),range(2))}
NORMAL = {(x,z):min((x^u,z^v) for u,v in C) for x,z in product(MASKS,repeat=2)
          if all(not bracket((x,z),c) for c in C)}
LABELS = sorted(set(NORMAL.values()))


def logical_coordinates():
    # A Darboux basis of the quotient. Coordinates 0..2 are X, 3..5 are Z.
    remaining = LABELS[1:]
    xs,zs = [],[]
    while remaining:
        x = remaining[0]
        z = next(t for t in remaining if bracket(x,t))
        xs.append(x)
        zs.append(z)
        remaining = [t for t in remaining if not bracket(x,t) and not bracket(z,t)]
    return {p:sum(bracket(p,q)<<i for i,q in enumerate(zs+xs)) for p in LABELS}


COORD = logical_coordinates()
BY_COORD = sorted(LABELS,key=COORD.get)
REPS = [set() for _ in LABELS]
for (x,z),p in NORMAL.items():
    if (x|z).bit_count() <= 4:
        REPS[COORD[p]].add(x|z)


def permute_mask(mask, perm):
    return sum(((mask>>i)&1)<<j for i,j in enumerate(perm))


def automorphisms():
    # Search GL(3,2) actions on sites plus a common one-qubit Clifford.
    # This set contains each symmetry we actually use, checked on the code.
    transforms = [(1,2),(2,1),(1,3),(3,1),(2,3),(3,2)]
    for p in product(range(1,8),repeat=3):
        perm = [((p[0] if i&1 else 0) ^ (p[1] if i&2 else 0)
                 ^ (p[2] if i&4 else 0)) for i in BITS]
        if len(set(perm)) < 8:
            continue
        site = [permute_mask(mask,perm) for mask in MASKS]
        for h,k in transforms:
            def action(pair):
                x,z = pair
                vals = [0,site[x],site[z],site[x^z]]
                return vals[h],vals[k]
            if all(action(v) in C for v in C):
                yield [COORD[NORMAL[action(v)]] for v in BY_COORD],site
    for offset in (1,2,4):
        site = [permute_mask(mask,[i^offset for i in BITS]) for mask in MASKS]
        yield [COORD[NORMAL[site[x],site[z]]] for x,z in BY_COORD],site


def parity(label):
    return ((label & (label>>3)).bit_count() & 1)


def orbit_ids(output=False):
    generators = list(automorphisms())
    if output:
        transformed = []
        for M,site in generators:
            shifts = [c for c in range(64) if all(parity(M[l]^c)==parity(l) for l in range(64))]
            assert len(shifts)==1
            transformed.append(([j^shifts[0] for j in M],site))
        generators = transformed
    mapping = [-1]*(64*256)
    orbits = []
    for index in range(len(mapping)):
        if mapping[index] >= 0:
            continue
        orbit = [index]
        mapping[index] = len(orbits)
        for value in orbit:
            l,t = divmod(value,256)
            for logical,site in generators:
                new = 256*logical[l]+site[t]
                if mapping[new] < 0:
                    mapping[new] = len(orbits)
                    orbit.append(new)
        orbits.append(orbit)
    return mapping,orbits


def free_orbits():
    mapping,orbits = orbit_ids()
    def allowed(item):
        l,t = divmod(item,256)
        return item == 0 or all((r|t).bit_count()>4 for r in REPS[l])
    for orbit in orbits:
        assert all(allowed(t)==allowed(orbit[0]) for t in orbit)
    ids = [i for i,o in enumerate(orbits) if allowed(o[0])]
    return [orbits[i] for i in ids]


def system():
    orbits = free_orbits()
    _, outputs = orbit_ids(output=True)
    # Unknowns a(l,t) are the mean squared Weyl expectations for exact support t.
    equations, inequalities = [], []
    for orbit in outputs:
        b,h = divmod(orbit[0],256)
        def factor(entry):
            l,t = divmod(entry,256)
            # Intersections with negative sites give a factor 4 instead of 2.
            sign = parity(b^l) ^ ((h&~t).bit_count() & 1)
            return (-1 if sign else 1) << (t.bit_count()+(h&t).bit_count())
        row = [sum(map(factor,o)) for o in orbits]
        if parity(b) ^ (h.bit_count()&1):
            equations.append(row)
        else:
            inequalities.append(row)
    return orbits,equations,inequalities


# The omitted orbit values are zero. Orbit zero is the identity and is one.
WITNESS = (
    (1, 3, 71680), (2, 967, 58720256), (3, 4977, 335544320),
    (4, 1863, 83886080), (7, 3349, 75694080), (11, 1069, 100925440),
    (13, 1069, 100925440), (14, 6221, 461373440), (15, 171, 6307840),
    (16, 3481, 50462720), (17, 251347, 9688842240), (18, 6221, 461373440),
    (19, 46223, 2348810240), (20, 10937, 587202560), (21, 7631, 340623360),
    (22, 9169, 454164480), (23, 75239, 5449973760), (24, 223087, 5813305344),
    (29, 2069, 1362493440), (31, 9173, 1362493440), (32, 925, 51904512),
    (33, 185, 7569408), (34, 1877, 100925440), (35, 1369, 25231360),
    (36, 73169, 5449973760), (37, 9211, 1089994752), (38, 334753, 29066526720),
    (39, 2357, 170311680), (40, 1056127, 87199580160), (41, 34163, 1409286144),
    (42, 1277, 241920), (45, 32839, 681246720), (46, 27571, 454164480),
    (47, 2217, 50462720), (48, 1787, 41287680), (49, 1753841, 87199580160),
    (50, 239711, 5449973760), (51, 145501, 5449973760), (52, 367571, 17439916032),
    (53, 1989623, 87199580160), (54, 213971, 12683575296), (55, 308069, 15854469120),
    (58, 17, 1105920), (61, 23197, 1362493440), (62, 1597, 90832896),
    (63, 2197, 170311680), (64, 49367, 2724986880), (65, 17, 276480),
    (67, 73, 17694720), (69, 93127, 5449973760), (70, 51143, 2724986880),
    (71, 170011, 17439916032), (74, 2941, 194641920), (75, 1369, 25231360),
    (76, 18163, 454164480), (77, 3977, 908328960), (78, 27791, 151388160),
    (80, 731, 17301504), (81, 21829, 605552640), (82, 6121, 544997376),
    (83, 2513779, 87199580160), (85, 82717, 5449973760), (86, 32497, 1816657920),
    (87, 953027, 87199580160), (88, 81713, 5449973760), (89, 1111499, 87199580160),
    (90, 493723, 17439916032), (91, 83963, 4227858432), (92, 354421, 29066526720),
    (93, 412199, 21139292160), (94, 19639, 1056964608),
)



def verify_full_transform(orbits, weights):
    """Replay every output sector by a separable integer transform."""
    denominator = lcm(*(w.denominator for w in weights))
    source = [[0]*256 for _ in range(64)]
    for orbit, weight in zip(orbits, weights):
        value = int(denominator*weight)
        for item in orbit:
            label, support = divmod(item,256)
            source[label][support] = value
    for b in range(64):
        line = [0]*256
        for label, row in enumerate(source):
            sign = -1 if parity(b^label) else 1
            for t, value in enumerate(row):
                line[t] += sign*value
        for bit in range(8):
            step = 1 << bit
            for start in range(0, 256, 2*step):
                for i in range(start,start+step):
                    x,y = line[i],line[i+step]
                    line[i],line[i+step] = x+2*y,-x+4*y
        for h, value in enumerate(line):
            if parity(b) ^ (h.bit_count()&1):
                assert value == 0, (b,h,value)
            else:
                assert value >= 0, (b,h,value)

def verify():
    orbits, equations, inequalities = system()
    assert len(orbits) == 95 and orbits[0] == [0]
    weights = [Fraction(0)]*len(orbits)
    weights[0] = Fraction(1)
    for i, numerator, denominator in WITNESS:
        assert i and not weights[i]
        weights[i] = Fraction(numerator, denominator)
    assert min(weights) >= 0

    for row in equations:
        assert sum(w*c for w,c in zip(weights,row)) == 0
    for row in inequalities:
        assert sum(w*c for w,c in zip(weights,row)) >= 0

    # Squared-expectation Parseval at each logical Pauli and contraction
    # under compression to the rank-eight qutrit subspace at each qutrit support.
    logical_norm = [Fraction(0)]*64
    compression = [Fraction(0)]*256
    for weight, orbit in zip(weights,orbits):
        for item in orbit:
            label, support = divmod(item,256)
            logical_norm[label] += weight * 8**support.bit_count()
            compression[support] += weight
    assert all(value == Fraction(3**8, 8) for value in logical_norm)
    assert max(compression) == 1
    verify_full_transform(orbits, weights)

    print(f"exact feasible witness: {len(orbits)} orbits, "
          f"{len(equations)} odd equations, {len(inequalities)} even inequalities")
    print("full transform: all 16384 sectors")
    print("isometry checks: 64 Parseval identities and 256 compression inequalities")


if __name__ == "__main__":
    verify()
