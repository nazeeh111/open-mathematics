"""Reference cell-pass accounting for KernelScans.lean."""
from contextlib import redirect_stdout
from io import StringIO
from itertools import product
import json
from random import Random

from audit_kernel import kernel, main as base, opening, family


def evaluate(z, digits):
    waste, (W, H, a, b, n), kind = kernel(z)
    pairs = [digits[i:i+2] for i in range(0, len(digits), 2)]
    if any(p not in {"00", "01", "10"} for p in pairs):
        return False, 0
    if kind != 2:
        return kind == 1 and len(pairs) == 0, 0
    if not (a and b and W*H == n*a*b + waste and len(pairs) == n + waste):
        return False, 0
    free = set(product(range(W), range(H)))
    charge = W+H+len(free)
    for letter in pairs:
        if not free:
            return False, charge+1
        charge += 8*(len(free)+1)
        x, y = min(free, key=lambda point: (point[1], point[0]))
        if letter == "00":
            w, h, cost = a, b, 1
        elif letter == "01":
            w, h, cost = b, a, 1
        else:
            w, h, cost = 1, 1, 0
        erase = set(product(range(x, x+w), range(y, y+h)))
        if n < cost or not erase.issubset(free):
            return False, charge
        free.difference_update(erase)
        n -= cost
    return n == 0 and not free, charge+len(free)+1


def emit(z, digits, expected=None):
    result, charge = evaluate(z, digits)
    assert expected is None or result == expected
    assert charge <= 300*(len(digits)+1)**4
    data = [*z, int(result), charge, *map(int, digits)]
    print(json.dumps(data, separators=(",", ":")))


def main():
    stream = StringIO()
    with redirect_stdout(stream):
        base()
    for line in stream.getvalue().splitlines():
        r = json.loads(line)
        emit(r[:5], "".join(map(str, r[13:])), bool(r[12]))
    small = (5, 5, 2, 3, 4)
    assert kernel(small) == (1, small, 2)
    for word in product(("00", "01", "10"), repeat=5):
        emit(small, "".join(word))
    rng = Random(552912)
    medium = (6, 4, 2, 3, 3)
    assert kernel(medium) == (6, medium, 2)
    for _ in range(80):
        emit(medium, "".join(rng.choices(("00", "01", "10"), k=9)))
    big = family(2**211)
    witness = opening()
    for i in (0, 1, 127, 249, 253):
        changed = witness[:i] + str(1-int(witness[i])) + witness[i+1:]
        emit(big, changed)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run without -O")
    main()
