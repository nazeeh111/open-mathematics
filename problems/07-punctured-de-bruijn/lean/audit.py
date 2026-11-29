"""Exhaustively audit the bounded Lean theorem using tuple operations."""
from itertools import product


def counts(n):
    period = 2**n - 1
    expected = set(product((0, 1), repeat=n)) - {(0,) * n}
    masks = tuple(product((0, 1), repeat=n))
    punctured = ideal = failures = 0
    for cycle in product((0, 1), repeat=period):
        doubled = cycle + cycle
        states = [doubled[i : i + n] for i in range(period)]
        if set(states) != expected:
            continue
        punctured += 1
        signs = tuple(1 - 2 * bit for bit in cycle)
        if any(
            sum(a * b for a, b in zip(signs, signs[k:] + signs[:k])) != -1
            for k in range(1, period)
        ):
            continue
        ideal += 1
        next_bits = (cycle[i % period] for i in range(n, n + period))
        transitions = tuple(zip(states, next_bits))
        if not any(
            all(sum(a * b for a, b in zip(mask, state)) % 2 == following
                for state, following in transitions)
            for mask in masks
        ):
            failures += 1
    return punctured, ideal, failures


if __name__ == "__main__":
    expected_counts = ((1, 1, 0), (3, 3, 0), (14, 14, 0), (240, 30, 0))
    for n, expected in enumerate(expected_counts, 1):
        observed = counts(n)
        if observed != expected:
            raise SystemExit(f"n={n}: got {observed}, expected {expected}")
        print(f"n={n}: punctured={observed[0]}, ideal={observed[1]}, failures={observed[2]}")
