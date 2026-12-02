"""Integer degree bounds and principal-interval cuts for order eight."""
from fractions import Fraction
from functools import cache
from itertools import accumulate

WEIGHTS = [346573640280, 156726247027, 99061162159, 68322728671,
           49770893583, 37763080994, 29565950277]
POTENTIAL = [0, *accumulate(WEIGHTS)]
SMALL_MAXIMUM = [1, 1, 2, 3, 10, 16, 48]


@cache
def exp_ceiling_floor(numerator):
    """Certify floor(exp(numerator / (2*10^12))) by bounding the Taylor tail."""
    x = Fraction(numerator, 2 * 10**12)
    term = Fraction(1)
    subtotal = term
    for k in range(1, 41):
        term *= x / k
        subtotal += term
    error = (term * x / 41) / (1 - x / 42)
    floor = int(subtotal)
    assert subtotal + error < floor + 1
    return floor


def balanced(edges):
    d, extra = divmod(edges, 8)
    potential = 8 * POTENTIAL[d - 1]
    if extra:
        potential += extra * WEIGHTS[d - 1]
    return exp_ceiling_floor(2 * potential)


def branch_test():
    # Canonical round s matches man i to i XOR s.
    rotations = []
    for s in range(7):
        delta = s ^ (s + 1)
        for i in range(8):
            j = i ^ delta
            if i < j:
                rotations.append(({i, j}, {i ^ s, j ^ s}))
    count = len(rotations)
    lower, upper = [1 << i for i in range(count)], [1 << i for i in range(count)]
    for j, (men, _) in enumerate(rotations):
        for i, (earlier, _) in enumerate(rotations[:j]):
            if men & earlier:
                lower[j] |= lower[i]
    for i in range(count):
        upper[i] = sum(1 << j for j in range(count) if lower[j] >> i & 1)

    @cache
    def leaf(mask):
        # Male connected components induce disjoint residual sets of women.
        groups = [{i} for i in range(8)]
        male_degree, female_degree = [0] * 8, [0] * 8
        selected = [(m, w) for i, (m, w) in enumerate(rotations) if mask >> i & 1]
        for men, women in selected:
            joined = set().union(*(group for group in groups if group & men))
            groups = [group for group in groups if group.isdisjoint(men)] + [joined]
            for man in men:
                male_degree[man] += 1
            for woman in women:
                female_degree[woman] += 1
        bound = 1
        for group in groups:
            women = set().union(*(w for m, w in selected if m & group))
            exponent = (sum(POTENTIAL[male_degree[m]] for m in group)
                        + sum(POTENTIAL[female_degree[w]] for w in women))
            factor = exp_ceiling_floor(exponent)
            if len(group) < len(SMALL_MAXIMUM):
                factor = min(factor, SMALL_MAXIMUM[len(group)])
            bound *= factor
        return bound

    @cache
    def adaptive(mask, depth):
        best = leaf(mask)
        if depth and mask:
            for i in range(count):
                if mask >> i & 1:
                    best = min(best, adaptive(mask & ~lower[i], depth - 1)
                               + adaptive(mask & ~upper[i], depth - 1))
        return best

    # Run local cuts against a known sharp profile, independently checked in best.json.
    full = (1 << count) - 1
    for depth in range(5):
        print("XOR profile, cut depth", depth, "upper", adaptive(full, depth))


if __name__ == "__main__":
    print("Degree-only upper bounds:", {e: balanced(e) for e in (24, 32, 44, 45, 64)})
    for total, first in ((64, 25), (65, 26), (66, 29)):
        values = [balanced(e) + balanced(total - e)
                  for e in range(first, total // 2 + 1)]
        print("combined edge budget", total, "smaller side at least", first,
              "largest upper", max(values))
    branch_test()
