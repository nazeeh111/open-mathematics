"""Exhaust normalized binary cycles with the window property through order 7."""

import json


def analyze(n):
    period = (1 << n) - 1
    representative = [-1] * period
    orbit_sizes = []
    for i, assigned in enumerate(representative):
        if assigned >= 0:
            continue
        j, size = i, 0
        while representative[j] < 0:
            representative[j] = len(orbit_sizes)
            j = 2 * j % period
            size += 1
        orbit_sizes.append(size)

    target_weight = (period + 1) // 2
    whole_cycle = (1 << period) - 1
    span_count, ideal_count = 0, 0
    correlation_failures = []
    for assignment in range(1 << len(orbit_sizes)):
        weights = sum(size for j, size in enumerate(orbit_sizes) if assignment >> j & 1)
        if weights != target_weight:
            continue
        sequence = [assignment >> j & 1 for j in representative]
        window = 0
        for bit in sequence[: n - 1]:
            window = (window << 1) | bit
        seen = {0}
        for bit in sequence[n - 1 :] + sequence[: n - 1]:
            window = ((window << 1) | bit) & period
            if window in seen:
                break
            seen.add(window)
        else:
            span_count += 1
            bits = sum(bit << j for j, bit in enumerate(sequence))
            failures = []
            for lag in range(1, period):
                rotated = ((bits << lag) | (bits >> (period - lag))) & whole_cycle
                distance = (bits ^ rotated).bit_count()
                if distance != target_weight:
                    failures.append([lag, period - 2 * distance])
            if failures:
                correlation_failures.append(
                    {
                        "sequence": "".join(map(str, sequence)),
                        "first_failing_lag_and_correlation": failures[0],
                        "failing_lag_count": len(failures),
                    }
                )
            else:
                ideal_count += 1

    return dict(
        order=n,
        doubling_orbits=len(orbit_sizes),
        span_count=span_count,
        ideal_count=ideal_count,
        correlation_failures=correlation_failures,
    )


if __name__ == "__main__":
    print(json.dumps([analyze(n) for n in range(1, 8)], indent=2))
