"""Exact three-to-four-draw fixture for the fixed-call reduction."""
from fractions import Fraction as F
from math import comb


def evaluate(gaps, escaped, horizon, slots):
    # Each pair gives the right endpoint and the survival on that interval.
    def call(threshold):
        left, total = 0, escaped
        for right, probability in gaps:
            total += max(0, right - max(left, threshold)) * probability
            left = right
        return total

    values = [F(0)] * (slots + 1)
    for _ in range(horizon):
        values = [F(0)] + [
            values[j] + call(values[j] - values[j - 1]) for j in range(1, slots + 1)
        ]
    left, prophet = 0, horizon * escaped
    for right, probability in gaps:
        capped = sum(min(slots, j) * comb(horizon, j) * probability**j
                     * (1 - probability)**(horizon - j) for j in range(horizon + 1))
        prophet += (right - left) * capped
        left = right
    return values[-1], prophet


def main():
    base = [(F(2, 3), F(3, 4)), (F(1), F(1, 2))]
    tail = base + [(F(4, 3), F(1, 5))]
    refined = [
        base[0], (F(9, 10), F(1, 2) + F(3, 140)),
        (F(1), F(9, 20)), tail[-1],
    ]
    results = []
    for name, gaps, escaped in [('base', base, F(1, 3)), ('tail', tail, F(4, 15)),
                                ('refined', refined, F(4, 15))]:
        short, _ = evaluate(gaps, escaped, 3, 2)
        long, prophet = evaluate(gaps, escaped, 4, 2)
        assert evaluate(gaps, escaped, 1, 1)[0] == 1
        assert short == F(5, 2)
        print(f'{name}: long online = {long}, long ratio = {long / prophet}')
        results.append((long, long / prophet))
    assert results[0][0] - results[1][0] == F(1, 30)
    assert results[1][0] - results[2][0] == F(1, 200)
    assert results[2][1] < results[1][1] < results[0][1]


if __name__ == '__main__':
    main()
