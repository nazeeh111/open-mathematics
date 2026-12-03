"""Exhaust the ordered boundary prescriptions of the punctured Heawood graph."""
from itertools import combinations, permutations, product

from pilot import accepts_constraints, named_constraints

PALETTE = range(6)
TETRA = tuple(combinations(range(4), 2))
OPPOSITES = ((0, 5), (1, 4), (2, 3))
# Each boundary triple is ordered (pendant, first arm, second arm).
BOUNDARY = [(10 + j, v) for j, (e, f) in enumerate(OPPOSITES)
            for v in (13 + j, 4 + e, 4 + f)]
CORE = [(v, 4 + i) for i, edge in enumerate(TETRA) for v in edge]
EDGES = BOUNDARY + CORE
INCIDENT, WINDOWS = named_constraints(EDGES)


def normalized(word):
    labels = {}
    return tuple(labels.setdefault(c, len(labels)) for c in word)


def prescriptions():
    triples = list(permutations(PALETTE, 3))
    return sorted({normalized((0, 1, 2) + s + t) for s, t in product(triples, repeat=2)})


def orbit(template):
    words = set()
    for p in permutations(range(4)):
        word = []
        for hub, middle in CORE:
            image = tuple(sorted(p[x] for x in TETRA[middle-4]))
            position = 2*TETRA.index(image) + image.index(p[hub])
            word.append(template[position])
        words.add(normalized(word))
    return sorted(words)


# Bit k names the kth permutation of colors on an interior template.
PERMS = list(permutations(PALETTE))
ALL = (1 << len(PERMS)) - 1
IMAGE = [[sum(1 << k for k, p in enumerate(PERMS) if p[c] == d)
          for d in PALETTE] for c in PALETTE]


def fit(template, boundary):
    """Simultaneously test every permutation of this template against the boundary."""
    def equality(a, b):
        if a >= 9 and b >= 9:
            return ALL if template[a-9] == template[b-9] else 0
        if a < 9 and b < 9:
            return ALL if boundary[a] == boundary[b] else 0
        outer, inner = sorted((a, b))
        return IMAGE[template[inner-9]][boundary[outer]]

    options = ALL
    for a,b in INCIDENT:
        options &= ~equality(a,b)
        if not options:
            return None
    for u,v in WINDOWS:
        options &= ~(equality(*u) & equality(*v))
        if not options:
            return None
    choice = (options & -options).bit_length() - 1
    return tuple(PERMS[choice][c] for c in template)


def four_color_templates():
    """Generate each restricted-growth word using at most four interior colors."""
    incident, windows = named_constraints(CORE)
    rules = [[] for _ in CORE]
    for a, b in incident:
        rules[max(a,b)].append(((a,b),))
    for u, v in windows:
        rules[max(*u,*v)].append((u,v))

    def visit(word, used):
        if len(word) == len(CORE):
            yield tuple(word)
            return
        tests = rules[len(word)]
        for c in range(min(4, used+1)):
            word.append(c)
            if all(any(word[i] != word[j] for i,j in rule) for rule in tests):
                yield from visit(word, max(used, c+1))
            word.pop()

    yield from visit([], 0)


def replay():
    boundaries = prescriptions()
    assert len(boundaries) == 2700
    digits = '011223243431'
    words = orbit(tuple(map(int, digits)))
    for boundary in boundaries:
        for template in words:
            interior = fit(template, boundary)
            if interior is not None:
                assert accepts_constraints((INCIDENT, WINDOWS), boundary + interior)
                break
        else:
            raise AssertionError(f'no extension for {boundary}')
    print('single template', digits, 'in', len(words), 'tetrahedral orders')
    print('All 2700 prescriptions extend, up to color renaming.')
    obstruction = (0,1,2, 0,3,4, 1,0,5)
    templates = list(four_color_templates())
    assert len(templates) == 83
    assert all(fit(t, obstruction) is None for t in templates)
    print('All 83 four-color interior patterns fail on boundary 012034105.')


if __name__ == '__main__':
    replay()
