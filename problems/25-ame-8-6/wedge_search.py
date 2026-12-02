"""Rank and exact Gauss-sum tests for cubic virtual-bit signs on the wedge."""
from itertools import combinations, product
from random import Random

from candidate import CUTS

# Local order x0,x1,z0,z1.
OMEGA = tuple(x for x in range(16) if ((x & (x >> 2) & 3).bit_count() & 1))
LOCAL_Q = ((1 << 0) | (1 << 2), (1 << 1) | (1 << 3))


def pack_labels(labels):
    return sum(x << (4 * j) for j, x in enumerate(labels))


WORDS = tuple(map(pack_labels, product(OMEGA, repeat=4)))


def xor_terms(terms):
    result = set()
    for term in terms:
        result.symmetric_difference_update((term,))
    return result


def gauss(quadratic, variables=16):
    """Exact sum of a Boolean quadratic sign over the full binary space."""
    terms = set(quadratic)
    free = variables
    while True:
        pair = next((m for m in terms if m.bit_count() == 2), None)
        if pair is None:
            return 0 if any(terms - {0}) else (-1 if 0 in terms else 1) * 2**(variables - (variables-free)//2)
        x = pair & -pair
        y = pair ^ x
        left, right, rest = [], [], set()
        for term in terms:
            if term == pair:
                continue
            if term & x:
                left.append(term ^ x)
            elif term & y:
                right.append(term ^ y)
            else:
                rest.add(term)
        rest.symmetric_difference_update(xor_terms(a | b for a in left for b in right))
        terms = rest
        free -= 2


PROJECTORS = tuple(
    (choice.bit_count() & 1, {m << (4 * j) for j in range(4)
                              if choice >> j & 1 for m in LOCAL_Q})
    for choice in range(16)
)


def overlap(terms):
    total = sum((-1 if parity else 1) * gauss(terms ^ q) for parity, q in PROJECTORS)
    assert total % 16 == 0
    return total // 16


def cut_terms(monomials, left, right):
    row_bits = {4 * site + j: 1 << (4 * k + j)
                for k, site in enumerate(left) for j in range(4)}
    col_bits = {4 * site + j: 1 << (4 * k + j)
                for k, site in enumerate(right) for j in range(4)}
    terms = []
    for monomial in monomials:
        a = sum(row_bits.get(b, 0) for b in monomial)
        b = sum(col_bits.get(b, 0) for b in monomial)
        if a and b:
            terms.append((a, b))
    return terms


def quadratic_class(term):
    bits = [i for i in range(16) if (term >> i) & 1]
    assert len(bits) == 2
    a, b = bits
    if a // 4 != b // 4:
        return 1 << (16*a+b)
    parity = sum((label & (1 << (a%4) | 1 << (b%4))) ==
                 (1 << (a%4) | 1 << (b%4)) for label in OMEGA) & 1
    return parity << (256+a//4)


def derivative_rank(terms):
    images = [0]*16
    for row, col in terms:
        if row.bit_count() == 1 and col.bit_count() == 2:
            images[row.bit_length()-1] ^= quadratic_class(col)
    basis = {}
    for vector in images:
        while vector:
            bit = vector.bit_length()
            if bit not in basis:
                basis[bit] = vector
                break
            vector ^= basis[bit]
    return len(basis)


def difference(terms, a, b):
    return xor_terms(col for row, col in terms
                    if ((row & a) == row) != ((row & b) == row))


def first_failure(terms):
    """Return a nonorthogonal row pair, or None if every pair is orthogonal."""
    for a, b in combinations(WORDS, 2):
        value = overlap(difference(terms, a, b))
        if value:
            return a, b, value
    return None


def main():
    assert len(OMEGA)==6
    assert {sum((a^b)==d for a in OMEGA for b in OMEGA) for d in range(1,16)} == {2}
    assert {sum((-1)**((a&d).bit_count() & 1) for a in OMEGA) for d in range(1,16)} == {-2,2}
    random = Random(25)
    pool = list(combinations(range(32),3))
    for size in (32,48,64,128,256,512):
        counts = [0,0,0]
        for _ in range(16):
            terms = random.sample(pool,size)
            for left,right in CUTS:
                cross = cut_terms(terms,left,right)
                if min(derivative_rank(cross),derivative_rank(cut_terms(terms,right,left))) < 16:
                    continue
                counts[0]+=1
                witness=first_failure(cross)
                counts[1 + (witness is None)]+=1
                if witness:
                    a,b,expected=witness
                    polynomial=difference(cross,a,b)
                    computed=sum((-1)**sum((x&m)==m for m in polynomial) for x in WORDS)
                    assert computed==expected
        print("sample size",size,"rank survivors",counts[0],
              "rejected by overlaps",counts[1],"perfect cuts",counts[2],flush=True)


def hadamard_phase(labels):
    """Boolean sign of a four-site tensor, with differences on pairs 01 and 23."""
    b = tuple((labels[i] // 3) ^ (labels[i+1] // 3) for i in (0,2))
    t = tuple((labels[i] % 3 - labels[i+1] % 3) % 3 for i in (0,2))
    normals = ((1,0),(0,1),(1,1),(1,2))
    normal = normals[2*b[0]+b[1]]
    return (b[0]*b[1]) ^ (sum(a*x for a,x in zip(normal,t)) % 3 == 0)


def four_site_certificate():
    cuts = ((0,1),(0,2),(0,3))
    fixed = []
    for cut in cuts:
        complement = tuple(i for i in range(4) if i not in cut)
        rows = []
        for pair in product(range(6),repeat=2):
            row = 0
            labels = [0]*4
            for i, v in zip(cut,pair):
                labels[i] = v
            for j, other in enumerate(product(range(6),repeat=2)):
                for i, v in zip(complement,other):
                    labels[i] = v
                row |= hadamard_phase(labels) << j
            rows.append(row)
        if all((a^b).bit_count()==18 for a,b in combinations(rows,2)):
            fixed.append(cut)
    assert fixed == [(0,2),(0,3)]
    return fixed


def degree_certificate(phase=hadamard_phase):
    # Four affine bit functions plus constant span all local even functions.
    # Pick one odd quadratic to complete a filtered basis.
    basis = (0,1,2,4,8,5)
    signatures = tuple(sum(((x&m)==m) << i for i,x in enumerate(OMEGA)) for m in basis)
    inverse = {}
    for vector in range(64):
        values = 0
        for i, sig in enumerate(signatures):
            if vector >> i & 1:
                values ^= sig
        inverse[values] = vector
    assert len(inverse)==64
    coefficients = {labels:phase(labels) for labels in product(range(6),repeat=4)}
    for i in range(4):
        for other in product(range(6),repeat=3):
            line = [(*other[:i],j,*other[i:]) for j in range(6)]
            bits = sum(coefficients[key] << j for j,key in enumerate(line))
            expansion = inverse[bits]
            for j,key in enumerate(line):
                coefficients[key] = expansion >> j & 1
    degrees = (0,1,1,1,1,2)
    return max(sum(degrees[j] for j in indices) for indices in coefficients if coefficients[indices])


if __name__ == "__main__":
    main()
    print("Four-site control perfect cuts",four_site_certificate())
    print("Four-site control restricted Boolean degree",degree_certificate())
