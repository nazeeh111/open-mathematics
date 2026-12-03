"""Independent computational-amplitude verification of the alternative pair."""
from itertools import combinations, product
from pathlib import Path

GENERATORS = (843, 2213, 6034, 3353, 425, 6387)
LOGICAL_Z, LOGICAL_X = 7160, 11948
ORDER = (1, 2, 6, 3, 4, 5, 0)
EDGES = tuple(combinations(range(7), 2))
SELECTOR = 1004
DIFFERENCE = (134, 1104, 0)


def bracket(left, right):
    return (((left & 127) & (right >> 7)).bit_count()
            + ((right & 127) & (left >> 7)).bit_count()) % 2


def pauli_phase(p, w, hermitian=False):
    x, z = p & 127, p >> 7
    return (-1) ** ((w & z).bit_count() % 2) * (
        1j ** ((x & z).bit_count() % 4) if hermitian else 1)


def move(p, amplitudes, hermitian=False):
    return {w ^ (p & 127): a * pauli_phase(p, w, hermitian)
            for w, a in amplitudes.items()}


def branch_amplitudes():
    for seed in range(128):
        branch = {seed: 1}
        for p in (*GENERATORS, LOGICAL_Z):
            for w, a in move(p, branch, True).items():
                branch[w] = branch.get(w, 0) + a
            branch = {w: a for w, a in branch.items() if a}
        if branch:
            return branch, move(LOGICAL_X, branch, True)
    raise AssertionError("empty eigenspace")


def binary_label(p):
    return (sum(bracket(p, g) << (i + 1) for i, g in enumerate(GENERATORS))
            | bracket(p, LOGICAL_Z) << 7 | bracket(p, LOGICAL_X))


def trits(index):
    return tuple(index // 3**i % 3 for i in range(7))


def moddot(x, y):
    return sum(a*b for a,b in zip(x,y)) % 3


def graph():
    row = next(line.split() for line in Path(__file__).with_name("seed_inputs.txt").read_text().splitlines()
               if line.startswith("0 0 "))
    matrix = [[0]*7 for _ in range(7)]
    for (i,j), amplitude in zip(EDGES, row[2]):
        matrix[i][j] = matrix[j][i] = int(amplitude)
    return {(i,j): matrix[ORDER[i]][ORDER[j]] for i,j in EDGES}


def binary_overlaps(branches, physical):
    x = physical & 127
    return tuple(sum(bra.get(w ^ x, 0).conjugate() * a * pauli_phase(physical, w)
                     for w, a in ket.items()) for bra in branches for ket in branches)


def shifted_phase(g, c, offset, x, a, b, point):
    shifted = [(r+s) % 3 for r,s in zip(point,x)]
    return (sum(weight * (point[i]*point[j]-shifted[i]*shifted[j]) for (i,j), weight in g.items())
            + moddot(offset, point) + b*moddot(c, point) - a*moddot(c, shifted)) % 3


def phase_sums(g, c, offset, x):
    # The exponent difference of the graph phases is affine in the point.
    zero = (0,) * 7
    values = []
    for a,b in product(range(2),repeat=2):
        constant = shifted_phase(g,c,offset,x,a,b,zero)
        linear = tuple((shifted_phase(g,c,offset,x,a,b,tuple(int(i==j) for i in range(7)))
                        -constant) % 3 for j in range(7))
        values.append((constant,linear))
    return values


def local_operators(s):
    for labels in product(range(4), repeat=3):
        yield sum(((v&1)<<i) | ((v>>1)<<(i+7)) for i,v in zip(s,labels))


def local_vectors(s):
    out = []
    for labels in product(range(3),repeat=3):
        row = [0]*7
        for i, l in zip(s,labels):
            row[i] = l
        out.append(tuple(row))
    return out


def verify_case(translated):
    g = graph()
    c = trits(SELECTOR)
    branches = branch_amplitudes()
    norm = sum(abs(a)**2 for a in branches[0].values())
    zero = (0,)*7
    representative = next(p for p in range(1<<14) if binary_label(p)==DIFFERENCE[0])
    shift = trits(DIFFERENCE[1]) if translated else zero
    if not translated:
        representative = 0
    checked=0
    for s in combinations(range(7),3):
        binary = [(p,binary_overlaps(branches,p ^ representative)) for p in local_operators(s)]
        vectors = local_vectors(s)
        for x in vectors:
            affine = phase_sums(g,c,shift,x)
            for z in vectors:
                ternary = tuple(constant if all((r+t)%3==0 for r,t in zip(linear,z))
                                else -1 for constant,linear in affine)
                for p, coefficients in binary:
                    totals = [0j,0j,0j]
                    for v, k in zip(coefficients,ternary):
                        if k >= 0:
                            totals[k] += v
                    if not translated and not p and x==z==zero:
                        assert totals == [2*norm, 0, 0]
                    else:
                        assert totals[0] == totals[1] == totals[2], (s,p,x,z,totals)
                    checked+=1
    print("translate" if translated else "seed", "physical masks checked",checked,
          "binary representative",representative)


if __name__ == "__main__":
    assert all(not bracket(a,b) for a,b in combinations(GENERATORS,2))
    assert bracket(LOGICAL_Z,LOGICAL_X)==1
    for p in (LOGICAL_Z,LOGICAL_X):
        assert all(not bracket(p,g) for g in GENERATORS)
    verify_case(False)
    verify_case(True)
