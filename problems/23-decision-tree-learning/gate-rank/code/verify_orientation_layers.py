"""Rare restrictions, nested examples and changes of data labels."""
from fractions import Fraction

import orientations as ot
from trees import demand, leaves, predict, summary
from verify_orientation_examples import board
from verify_orientations import emit, exercise


def rare():
    _, grid = board(3)
    for k in (4, 30):
        low = (1 << k)-1
        full = (1 << (k+9))-1
        n = k+9

        def f(word):
            return grid(2*(word >> k)+int(word & low == low))

        for eps in (Fraction(1, 8), Fraction(1, 2 << n)):
            for learn in (ot.learn, ot.learn_local):
                log = {}
                tree = learn(n, 40*(k+1), eps, f, log)
                count, depth = summary(tree)
                wrong = [0, 0]
                volume = [0, 0]
                # The two types of control assignment have very different
                # multiplicities. Sum them separately at every leaf.
                for used, high, label in leaves(tree):
                    ways = 1 << (k-(used & low).bit_count())
                    one = int(not (low & used & ~high))
                    for raw in range(512):
                        if ((raw << k) ^ high) & used & ~low:
                            continue
                        for c, weight in enumerate((ways-one, one)):
                            volume[c] += weight
                            if grid(2*raw+c) != label:
                                wrong[c] += weight
                    if eps < Fraction(1, 1 << n):
                        demand(f(high) == f(high | (full ^ used)) == label, 'corners')
                demand(volume == [low*512, 512], 'rare volumes')
                demand(Fraction(sum(wrong), 1 << n) == Fraction(log['error']) <= eps,
                       'rare error')
                demand(count == log['leaves'] and depth == log['depth'], 'shape')
                for x in (low, 0, low ^ 1):
                    for g in range(512):
                        y = (g << k) | x
                        if not sum(wrong):
                            demand(predict(tree, y) == f(y), 'sample')
                emit(case='rare', k=k, eps=str(eps), method=learn.__name__,
                     volume=volume, errors=wrong, **log)


def nested():
    _, square = board(2)
    for height in (2, 3):
        n = 1+4*height

        def f(x):
            last = (x >> (n-1)) & 1
            for j in reversed(range(height)):
                last = square(((x >> (4*j)) & 15) | (last << 4))
            return last

        size = min(1 << n, 14**height)
        for method in (ot.learn, ot.learn_local):
            for eps in (Fraction(1, 8), Fraction(1, 2 << n)):
                log, wrong, _ = exercise(method, n, size, eps, f)
                demand(log.get('prime_gates', height) == height, 'hierarchy')
                emit(case='nested', height=height, eps=str(eps),
                     wrong=wrong, method=method.__name__, **log)


if __name__ == '__main__':
    rare()
    nested()
