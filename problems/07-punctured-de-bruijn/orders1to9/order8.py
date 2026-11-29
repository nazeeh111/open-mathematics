"""Four explicit classes cover order eight using Cheng's published count."""
import json
import math
from pathlib import Path
from check import complexity


def multiply(left, right):
    product = 0
    while right:
        if right & 1:
            product ^= left
        right >>= 1
        left <<= 1
        if left & 256:
            left ^= 0x11D
    return product


def power(value, exponent):
    result = 1
    while exponent:
        if exponent & 1:
            result = multiply(result, value)
        value = multiply(value, value)
        exponent >>= 1
    return result


def trace(value, degree=8):
    result = 0
    for _ in range(degree):
        result ^= value
        value = multiply(value, value)
    return result


powers = [power(2, index) for index in range(255)]
assert len(set(powers)) == 255
representatives = [[trace(value) for value in powers]]
representatives.append([
    trace(power(value ^ power(value, 16), 7), 4) for value in powers
])
for offset in (0, 1):
    image = {power(value, 57) ^ power(value ^ 1, 57) ^ offset
             for value in range(256)}
    sequence = [int(value in image) for value in powers]
    if sum(sequence) == 127:
        sequence = [1 - symbol for symbol in sequence]
    representatives.append(sequence)


def canonical(sequence):
    variants = []
    for unit in range(255):
        if math.gcd(unit, 255) != 1:
            continue
        decimated = ''.join(str(sequence[index * unit % 255])
                            for index in range(255))
        doubled = decimated * 2
        variants.append(min(doubled[index:index + 255] for index in range(255)))
    return min(variants)


assert len({canonical(sequence) for sequence in representatives}) == 4
results = []
for name, sequence in zip(('Singer', 'GMW-r7', 'Kasami-57-offset0',
                           'Kasami-57-offset1'), representatives):
    assert sum(sequence) == 128, (name, sum(sequence), set(sequence))
    assert all(sum(1 if sequence[index] == sequence[(index + shift) % 255]
                   else -1 for index in range(255)) == -1
               for shift in range(1, 255))
    hits = []
    tested = 0
    for unit in range(255):
        if math.gcd(unit, 255) != 1:
            continue
        tested += 1
        decimated = [sequence[index * unit % 255] for index in range(255)]
        windows = {sum(decimated[(index + offset) % 255] << offset
                       for offset in range(8)) for index in range(255)}
        if len(windows) == 255 and 0 not in windows:
            length = complexity(decimated * 2)
            assert length == 8
            hits.append(dict(unit=unit, linear_complexity=length))
    results.append(dict(name=name, sequence=''.join(map(str, sequence)),
                        unit_decimations=tested, punctured_hits=len(hits),
                        hits=hits))
Path(__file__).with_name('order8-results.json').write_text(
    json.dumps(results, indent=2) + '\n'
)
for result in results:
    print(result['name'], result['punctured_hits'])
