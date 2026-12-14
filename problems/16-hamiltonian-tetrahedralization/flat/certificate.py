"""Export or check the small inputs to the two Lean kernel computations."""

import argparse
from collections import defaultdict
from itertools import chain

from windows import ALL, HERE, SIGN, faces, switches, windows

NAME = {v: k for k, v in SIGN.items()} | {ALL: "?"}


def word(c):
    return "".join(map(str, c))


def priorities(w, domain):
    """Partition the oriented faces by static branch count for the Lean search."""
    count = defaultdict(int)
    twins = [set(a) | set(b) for a, b in [w.marks[:2], w.marks[2:]]]
    for c, values in domain.items():
        if set(c) in twins:
            continue
        for s in values:
            if s:
                for f, d in faces(c, s):
                    count[f, d] += 1
    masks = [0] * (max(count.values()) + 1)
    for (f, d), j in count.items():
        code = sum(1 << v for v in f) + (512 if d < 0 else 0)
        masks[j] |= 1 << code
    return [m for m in masks[1:-1] if m]


def record(w, constraints, p, q):
    domain, steps = w.propagate(constraints)
    cells = " ".join(NAME[(s,)] + word(c) for c, s in sorted(w.tree.items()))
    flat = " ".join(map(word, w.flat))
    marks = " ".join(map(word, w.marks))
    requirements = " ".join(NAME[d] + word(c) for c, d in constraints.items())
    proof = " ".join(NAME[d] + word(c) + "@" + word(L) for c, d, L in steps)
    final = "".join(NAME[domain[t]] for t in w.quads)
    hints = "" if p else " ".join(map(str, priorities(w, domain)))
    values = [
        w.label,
        cells,
        flat,
        marks,
        requirements,
        proof,
        final,
        " ".join(map(word, p)),
        " ".join(map(word, q)),
        hints,
    ]
    return " | ".join(x or "." for x in values)


def report(write=False):
    data = windows()
    negative = ((k, w.exception, (), ()) for k, w in data.items() if w.exception)
    contents = "".join(
        record(data[k], g, p, q) + "\n" for k, g, p, q in chain(switches(), negative)
    )
    path = HERE / "kernel.txt"
    if write:
        path.write_text(contents, encoding="ascii")
    assert path.read_text(encoding="ascii") == contents
    print("Lean input agrees with the case files and the derived signs.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    parser = argparse.ArgumentParser()
    parser.add_argument("--write", action="store_true")
    report(parser.parse_args().write)
