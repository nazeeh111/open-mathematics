"""Compute the class-eight image of the finite upper-central lift subgroup.

The sixth lower-central term in the class-eight model is elementary abelian.
An elementary partial conjugation is the identity on every graded layer.
Its difference from the identity therefore raises filtration degree by one.
Any product of three differences vanishes on that term, so words in at most
two elementary partial conjugations span the same orbit image as all words.
"""

from ast import literal_eval
from collections import Counter, deque
from functools import cache
from itertools import combinations, permutations
from pathlib import Path

from class8_filtered_lower import a, prod, red, sq


CAP = 8
MARKS = tuple(a.letters)
PARTIALS = tuple((i, j) for i, j in permutations(range(4), 2))


class Span:
    """Eliminate on the lowest monomial to respect the degree filtration."""

    def __init__(self):
        self.rows = {}

    def add(self, value):
        while value:
            pivot = (value & -value).bit_length() - 1
            if pivot not in self.rows:
                self.rows[pivot] = value
                return
            value ^= self.rows[pivot]

    def quotient(self, value):
        for pivot, row in sorted(self.rows.items()):
            if value & (1 << pivot):
                value ^= row
        return value

    def dimensions(self):
        ranks = Counter(len(a.words[pivot]) for pivot in self.rows)
        if any(i not in (6, 7, 8) for i in ranks):
            raise ValueError("The lift image must lie in the sixth term")
        return [ranks[i] for i in range(6, 9)]


def product(left, right):
    return prod(left, right, CAP)


@cache
def bracket(left, right):
    # Both inputs are genuine square-one words.
    return sq(product(left, right), CAP)


def left_normed(letters):
    output, *tail = letters
    for letter in tail:
        output = bracket(output, letter)
    return output


def marking_product(word, marks):
    value = 0
    for i in word:
        value = product(value, marks[i - 1])
    return value


@cache
def partial(marks, action):
    i, j = action
    image = product(product(marks[j], marks[i]), marks[j])
    return marks[:i] + (image,) + marks[i + 1:]


def seed_values(marks, combine=bracket):
    """Evaluate both tree orbits on a single four-mark substitution."""
    outputs = []
    for i, j, k, ell in permutations(range(4)):
        a_i, a_j, a_k, a_l = (marks[i], marks[j], marks[k], marks[ell])
        x = combine(a_i, a_j)
        if i < j and k < ell:
            outputs.append(combine(combine(x, a_k), combine(x, a_l)))
        outputs.append(combine(combine(x, combine(a_i, a_k)), combine(a_i, a_l)))
    return outputs



def leading_bracket(left, right):
    return a.mul(left, right, CAP) ^ a.mul(right, left, CAP)


@cache
def leading_difference(value, action):
    """The first positive-degree change under a partial conjugation."""
    i, j = action
    output = 0
    for position in a.positions(value):
        word = a.words[position]
        for k, letter in enumerate(word):
            if letter != i:
                continue
            for replacement in ((j, i), (i, j)):
                changed = word[:k] + replacement + word[k + 1:]
                index = a.index.get(changed)
                if index is not None:
                    output ^= 1 << index
    return output

def squarefree_tail_masks(normal_image):
    """Coordinates in the ordered basis [s,c,d,b], [s,d,b,c]."""
    s = left_normed(MARKS + MARKS[:1])

    def tail(word):
        value = s
        for i in word:
            value = bracket(value, MARKS[i])
        return normal_image.quotient(value)

    u = tail((2, 3, 1))
    v = tail((3, 1, 2))
    assert len({0, u, v, u ^ v}) == 4
    masks = {0: 0, u: 1, v: 2, u ^ v: 3}
    result = [masks[tail(word)] for word in permutations((1, 2, 3))]
    assert result == [2, 2, 3, 1, 2, 3]
    print("Squarefree s-tail masks (bcd,bdc,cbd,cdb,dbc,dcb):", result, flush=True)


def seed_orbit(normal_image):
    """Compute the marked conjugacy graph and the linear span of the s-tails."""
    s = left_normed(MARKS + MARKS[:1])
    original = normal_image.quotient(s)

    def conjugate(value, mark):
        return normal_image.quotient(red(a.conjugate(value, mark), CAP))

    distances = {original: 0}
    pending = deque([original])
    orbit_span = Span()
    while pending:
        value = pending.popleft()
        orbit_span.add(value)
        for mark in MARKS:
            image = conjugate(value, mark)
            if image not in distances:
                distances[image] = distances[value] + 1
                pending.append(image)

    tails = {original: (1, 2, 3, 4, 1)}
    tail_span = Span()
    for depth in range(4):
        for value in tails:
            tail_span.add(value)
        print(f"s-tail rank through depth {depth}:", len(tail_span.rows))
        if depth < 3:
            tails = {
                value ^ conjugate(value, mark): word + (i,)
                for value, word in tails.items() for i, mark in enumerate(MARKS, 1)
            }

    assert len(tail_span.rows) == len(orbit_span.rows)
    assert all(tail_span.quotient(value) == 0 for value in orbit_span.rows.values())
    print("s conjugacy orbit size:", len(distances))
    print("s conjugacy orbit radius from s:", max(distances.values()))
    print("s conjugacy orbit distance histogram:", sorted(Counter(distances.values()).items()))
    return tails


def final_layer(normal_image, s_tails):
    x, y, z, w = MARKS
    matchings = [bracket(bracket(x, y), bracket(z, w)),
                 bracket(bracket(x, z), bracket(y, w)),
                 bracket(bracket(x, w), bracket(y, z))]
    span = Span()
    for i, j in combinations(range(3), 2):
        vector = normal_image.quotient(bracket(matchings[i], matchings[j]))
        print(f"Matching mutual bracket {i + 1},{j + 1} support:", vector.bit_count())
        span.add(vector)
    print("Matching mutual bracket rank:", len(span.rows))
    for vector, word in sorted(s_tails.items(), key=lambda item: item[1]):
        if span.quotient(vector):
            span.add(vector)
            print("Independent degree-eight s tail:", word)
    print("Matching brackets and degree-eight tails join rank:", len(span.rows))

    assert len(span.rows) == 2


def main():
    source = Path(__file__).with_name("upper_central_automorphic_bases.g").read_text()
    words = literal_eval(source.split(":=", 1)[1].rstrip().removesuffix(";;"))
    span = Span()
    for outer, substitutions in words:
        marks = [marking_product(word, MARKS) for word in substitutions]
        span.add(left_normed([marks[i - 1] for i in outer]))
    print("Prior class-eight span by degree:", span.dimensions(), flush=True)
    assert span.dimensions() == [0, 24, 48]

    for vector in seed_values(MARKS):
        span.add(vector)
    print("Depth 0 ranks:", span.dimensions(), flush=True)
    for action in PARTIALS:
        for vector in seed_values(partial(MARKS, action)):
            span.add(vector)
    print("Depth 1 ranks:", span.dimensions(), flush=True)

    # A double difference sees only degree six of a seed. Compute the
    # degree-eight change on its unreduced leading commutator polynomial.
    # The derivation on a marked letter follows by expanding its conjugate.
    for vector in seed_values(MARKS, leading_bracket):
        for inner in PARTIALS:
            first = leading_difference(vector, inner)
            for outer in PARTIALS:
                span.add(red(leading_difference(first, outer), CAP))
    print("Depth 2 ranks:", span.dimensions(), flush=True)
    ranks = span.dimensions()
    assert ranks == [14, 44, 58]
    full_rank = sum(ranks) + 44
    print("Lift image log order:", full_rank)
    print("Finite image after killing lifts log order:", 268 - full_rank)
    squarefree_tail_masks(span)
    final_layer(span, seed_orbit(span))


if __name__ == "__main__":
    main()
