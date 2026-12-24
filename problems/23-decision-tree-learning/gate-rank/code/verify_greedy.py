"""Exact greedy experiments on small monotone targets. No training estimates.

Optimize the number of occurrences, including both continuations, subject to
each rule. Use symmetry only while planning. Rebuild and check every tree.
"""
from fractions import Fraction
from functools import cache
from itertools import product
from json import dumps
from math import comb

from trees import demand, predict, summary, unfold
from verify_ranks import triple, split


def emit(**data):
    print(dumps(data, sort_keys=True), flush=True)


def paired_rank():
    # u v A a1 a2 a3 z1 z2 z3 d1 d2 d3
    def target(x):
        u, v, flag = x & 1, x >> 1 & 1, x >> 2 & 1
        a, z, d = (x >> j & 7 for j in (3, 6, 9))
        h, k, t = a or z & d, a & z, a & z & 1
        return int(bool((u and v) or ((u or v) and t)
                        or (flag and ((u and h) or (v and k)))))

    v = tuple(target(x) for x in range(4096))
    for x, y in enumerate(v):
        demand(all(y <= v[x | 1 << j] for j in range(12)), 'monotonicity')
    for b in (0, 1):
        good = [m for m in range(4096) if m.bit_count() <= 2 and v[m if b else 4095^m] == b]
        demand(good == [3], 'unique shortest pair')
    opt = triple(v)
    branches = [triple(side) for i in (0, 1) for side in split(v, i)]
    demand(opt == [3, 4, 3] and all(o == opt for o in branches), 'rank counterexample')
    emit(case='rank', n=12, inputs=len(v), shortest=[[1, 2], [1, 2]],
         optimum=opt, restricted=branches, best_shortest_first_rank=opt[0]+1)


class Layer:
    """Switch with a majority data block and a constant or majority suffix.

    State has (free count, required ones) in each symmetric group. When a
    group is settled drop its remaining irrelevant bits. A zero-length
    suffix has threshold zero, giving the constant one.
    """

    def __init__(self, width, data, suffix):
        self.width = width
        self.n = 2*width + data + suffix
        self.initial = ((width, 1), (width, width), (data, 1+data//2),
                        (suffix, (1+suffix)//2))
        self.starts = (0, width, 2*width, 2*width+data)

    def oracle(self, x):
        a, g, y, z = ((x >> j & ((1 << n)-1)).bit_count() >= r
                      for j, (n, r) in zip(self.starts, self.initial))
        return int((a and g) or (a and y) or (g and z))

    @staticmethod
    def pin(state, j, b):
        n, r = state[j]
        value = (0, 0) if r <= b else ((0, 1) if r-b >= n else (n-1, r-b))
        return state[:j] + (value,) + state[j+1:]

    @cache
    def mean(self, state):
        a, g, y, z = (Fraction(sum(comb(n, v) for v in range(r, n+1)), 1 << n)
                      for n, r in state)
        return a*g + a*(1-g)*y + (1-a)*g*z

    @cache
    def shortest(self, state, sign):
        width = self.n+1
        eligible = set()
        # For each group it suffices to force the chosen sign or leave it
        # free. Inclusion-minimal pins use a shortest threshold witness.
        for choice in product(*[(0, 1) if n else (0,) for n, _ in state]):
            a, g, y, z = ((r == 0) if not n else (sign if chosen else 1-sign)
                          for chosen, (n, r) in zip(choice, state))
            if ((a and g) or (a and y) or (g and z)) != sign:
                continue
            pins = sum((r if sign else n+1-r)
                       for (n, r), chosen in zip(state, choice) if chosen)
            if pins < width:
                eligible.clear()
                width = pins
            if pins == width:
                eligible.update(j for j, chosen in enumerate(choice) if chosen)
        return width, eligible

    @cache
    def choices(self, state, rule):
        gains = {j: self.mean(self.pin(state, j, 1))-self.mean(self.pin(state, j, 0))
                 for j, (n, _) in enumerate(state) if n}
        relevant = {j for j, v in gains.items() if v > 0}
        if rule == 'all':
            return relevant
        leaders = {j for j, v in gains.items() if v == max(gains.values())}
        if rule == 'influence':
            return leaders
        prev = self.shortest(state, 0)[1]
        pos = self.shortest(state, 1)[1]
        # Within a group, if any bit occurs all positions are interchangeable.
        if rule == 'joint_intersection':
            return leaders | (prev & pos)
        demand(rule == 'joint_union', 'rule')
        return leaders | prev | pos

    @cache
    def solve(self, state, rule):
        mu = self.mean(state)
        if mu in (0, 1):
            return 1, None
        return min((sum(self.solve(self.pin(state, j, b), rule)[0] for b in (0, 1)), j)
                   for j in sorted(self.choices(state, rule)))

    def test(self):
        results = {}
        for rule in ('all', 'influence', 'joint_intersection', 'joint_union'):
            def instruction(state):
                _, j = self.solve(state, rule)
                if j is None:
                    return int(self.mean(state))
                i = self.starts[j] + self.initial[j][0]-state[j][0]
                return 1 << i, self.pin(state, j, 0), self.pin(state, j, 1)
            tree = unfold(self.initial, instruction)
            count, depth = summary(tree)
            demand(count == self.solve(self.initial, rule)[0], 'expanded count')
            demand(all(predict(tree, x) == self.oracle(x) for x in range(1 << self.n)),
                   'ordinary predictions')
            results[rule] = dict(roots=['AGYZ'[i] for i in sorted(self.choices(self.initial, rule))],
                                 leaves=count, depth=depth)
        emit(case='one_layer', width=self.width, data=self.initial[2][0], suffix=self.initial[3][0],
             inputs=1 << self.n, results=results)
        return results


if __name__ == '__main__':
    for w, y, z in [(3, 3, 0), (4, 3, 0), (5, 5, 0), (6, 5, 0),
                    (4, 3, 3), (4, 3, 5), (4, 3, 7)]:
        result = Layer(w, y, z).test()
    demand(result['joint_intersection']['leaves'] > result['all']['leaves'], 'strict gap')
    paired_rank()
