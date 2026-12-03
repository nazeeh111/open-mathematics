"""Exact child norms, lookahead scores, and the rare-gate norm gap."""
from fractions import Fraction as F
from functools import cache
import unittest


def cofactor(values, bit, answer):
    return tuple(value for i, value in enumerate(values) if ((i >> bit) & 1) == answer)


def norm(values, weight=F(1)):
    a = list(values)
    step = 1
    while step < len(a):
        for start in range(0, len(a), 2*step):
            for i in range(start, start+step):
                u, v = a[i], a[i+step]
                a[i], a[i+step] = u+v, u-v
        step *= 2
    return sum(weight**mask.bit_count()*abs(v) for mask,v in enumerate(a))/len(a)


@cache
def sizes(values):
    if len(set(values)) == 1:
        return 1, 1
    choices = []
    for i in range(len(values).bit_length()-1):
        left, right = (cofactor(values, i, j) for j in (0, 1))
        opt_l, greedy_l = sizes(left)
        opt_r, greedy_r = sizes(right)
        choices.append((norm(left)+norm(right), opt_l+opt_r, greedy_l+greedy_r))
    best = min(score for score, _, _ in choices)
    return min(opt for _,opt,_ in choices), min(g for score,_,g in choices if score == best)


def lookahead(values, depth, weight):
    def split(t, i, remaining):
        return sum(best(cofactor(t,i,b), remaining-1) for b in (0,1))/2

    @cache
    def best(t, remaining):
        score = norm(t, weight)
        if remaining:
            for i in range(len(t).bit_length()-1):
                score = min(score, split(t, i, remaining))
        return score

    return [split(values,i,depth) for i in range(len(values).bit_length()-1)]


class SpectralSplitTests(unittest.TestCase):
    def test_optimal_tie_breaking(self):
        values = tuple(1 if (6038 >> (15-i)) & 1 else -1 for i in range(16))
        self.assertEqual(sizes(values), (10, 14))

    def test_lookahead_on_coded_multiplexers(self):
        def sign(x):
            address = (x & 7).bit_count() % 2
            block = 3 + 3*address
            selected = block + 1 + ((x >> block) & 1)
            return 1-2*((x >> selected) & 1)
        table = tuple(sign(x) for x in range(512))
        for weight in (F(1), F(1, 2)):
            for horizon in (1, 2):
                scores = lookahead(table,horizon,weight)
                self.assertGreater(min(scores[:3]),min(scores[3:]))

    def test_gated_norm(self):
        # Two hidden gate bits, one address bit and two payload bits.
        for anchor in range(4):
            table = tuple(1 if x & 3 != anchor else
                          1-2*((x >> (3+((x>>2)&1))) & 1) for x in range(32))
            self.assertEqual(norm(table), F(7,2))
