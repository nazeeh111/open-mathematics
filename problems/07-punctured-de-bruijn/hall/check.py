"""Check the finite prime-period Hall sextic family using exact arithmetic."""

import json
from pathlib import Path


def prime_factors(number):
    """Return the distinct prime divisors of a positive integer."""
    factors = []
    divisor = 2
    while divisor * divisor <= number:
        if number % divisor == 0:
            factors.append(divisor)
            while number % divisor == 0:
                number //= divisor
        divisor += 1
    if number > 1:
        factors.append(number)
    return factors


def linear_complexity(sequence):
    """Compute binary linear complexity by Berlekamp–Massey."""
    connection = previous_connection = 1
    complexity = 0
    displacement = 1
    history = 0
    for index, symbol in enumerate(sequence):
        history = (history << 1) | symbol
        discrepancy = (connection & history).bit_count() % 2
        if discrepancy:
            old_connection = connection
            connection ^= previous_connection << displacement
            if 2 * complexity <= index:
                complexity = index + 1 - complexity
                previous_connection = old_connection
                displacement = 1
            else:
                displacement += 1
        else:
            displacement += 1
    return complexity


def check_period(period):
    """Check all generator orientations and sextic decimation classes."""
    order = (period + 1).bit_length() - 1
    divisors = prime_factors(period - 1)
    generator = next(
        candidate for candidate in range(2, period)
        if all(
            pow(candidate, (period - 1) // divisor, period) != 1
            for divisor in divisors
        )
    )
    labels = [-1] * period
    residue = 1
    for exponent in range(period - 1):
        labels[residue] = exponent % 6
        residue = residue * generator % period

    period_mask = (1 << period) - 1
    window_mask = (1 << order) - 1
    shift_representatives = [pow(generator, index, period) for index in range(6)]
    candidates = []
    # Primitive-generator changes multiply class indices by 1 or 5 modulo 6.
    # Unit time decimations add their sextic class to those indices.
    for orientation in (1, 5):
        for class_shift in range(6):
            classes = sorted({
                (orientation * index + class_shift) % 6
                for index in (0, 1, 3)
            })
            # Complement the support to obtain weight (period + 1) / 2.
            sequence = [int(label not in classes) for label in labels]
            bits = int("".join(map(str, reversed(sequence))), 2)
            correlations = []
            # Sixth-power invariance makes correlation constant on each coset.
            for shift in shift_representatives:
                rotated = (
                    (bits >> shift) | (bits << (period - shift))
                ) & period_mask
                correlations.append(period - 2 * (bits ^ rotated).bit_count())
            ideal = all(value == -1 for value in correlations)

            windows = set()
            window = 0
            for index in range(order):
                window = (window << 1) | sequence[index]
            for index in range(period):
                windows.add(window)
                next_symbol = sequence[(index + order) % period]
                window = ((window << 1) & window_mask) | next_symbol
            punctured = len(windows) == period and 0 not in windows
            complexity = (
                linear_complexity(sequence * 2) if punctured and ideal else None
            )
            candidates.append(dict(
                classes=classes,
                correlations=correlations,
                ideal=ideal,
                distinct_windows=len(windows),
                zero_present=0 in windows,
                punctured=punctured,
                linear_complexity=complexity,
                m_sequence=complexity == order if complexity is not None else False,
            ))
    return dict(
        p=period, n=order, primitive_root=generator, candidates=candidates
    )


def main():
    results = [check_period(period) for period in (31, 127, 131071)]
    output_path = Path(__file__).with_name("results.json")
    output_path.write_text(json.dumps(results, indent=2) + "\n")
    for result in results:
        candidates = result["candidates"]
        print(
            result["p"],
            "ideal", sum(candidate["ideal"] for candidate in candidates),
            "punctured ideal", sum(
                candidate["ideal"] and candidate["punctured"]
                for candidate in candidates
            ),
        )


if __name__ == "__main__":
    main()
