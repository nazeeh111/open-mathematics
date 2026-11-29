"""Enumerate every doubling-invariant normalized support through order seven."""
import json
from pathlib import Path


def orbits(period):
    remaining = set(range(period))
    result = []
    while remaining:
        orbit = []
        element = min(remaining)
        while element not in orbit:
            orbit.append(element)
            remaining.remove(element)
            element = 2 * element % period
        result.append(orbit)
    return result


def complexity(sequence):
    connection = previous = 1
    length = 0
    displacement = 1
    history = 0
    for index, symbol in enumerate(sequence):
        history = (history << 1) | symbol
        if (connection & history).bit_count() % 2:
            old = connection
            connection ^= previous << displacement
            if 2 * length <= index:
                length = index + 1 - length
                previous = old
                displacement = 1
            else:
                displacement += 1
        else:
            displacement += 1
    return length


def check(order):
    period = 2 ** order - 1
    weight = 2 ** (order - 1)
    blocks = orbits(period)
    masks = [sum(1 << index for index in block) for block in blocks]
    sizes = list(map(len, blocks))
    candidates = []

    def extend(index, remaining, bits):
        if remaining == 0:
            candidates.append(bits)
            return
        if index == len(blocks) or sum(sizes[index:]) < remaining:
            return
        extend(index + 1, remaining, bits)
        if sizes[index] <= remaining:
            extend(index + 1, remaining - sizes[index], bits | masks[index])

    extend(0, weight, 0)
    ideal_count = 0
    hits = []
    full = (1 << period) - 1
    representatives = [block[0] for block in blocks if block[0] != 0]
    for bits in candidates:
        if any(period - 2 * (bits ^ (
            ((bits >> shift) | (bits << (period - shift))) & full
        )).bit_count() != -1 for shift in representatives):
            continue
        ideal_count += 1
        sequence = [(bits >> index) & 1 for index in range(period)]
        windows = {
            sum(sequence[(index + offset) % period] << offset
                for offset in range(order))
            for index in range(period)
        }
        if len(windows) == period and 0 not in windows:
            length = complexity(sequence * 2)
            assert length == order
            hits.append(dict(bits_hex=hex(bits), linear_complexity=length))
    return dict(order=order, period=period, doubling_orbits=len(blocks),
                weight_candidates=len(candidates), ideal_supports=ideal_count,
                punctured_hits=len(hits), hits=hits)


if __name__ == '__main__':
    results = [check(order) for order in range(1, 8)]
    Path(__file__).with_name('results.json').write_text(
        json.dumps(results, indent=2) + '\n'
    )
    for result in results:
        print({key: value for key, value in result.items() if key != 'hits'})
