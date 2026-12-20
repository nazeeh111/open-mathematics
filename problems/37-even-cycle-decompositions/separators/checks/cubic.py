"""Read the seven local certificates from the printed table in cubic.tex."""
from collections import Counter
from pathlib import Path
import re
import sys


def need(condition, reason):
    if not condition:
        raise ValueError(reason)


def edge(a, b):
    return tuple(sorted((a, b)))


def verify(filename):
    text = Path(filename).read_text()
    lines = text.split(r"\begin{array}{cc|lll}")[1].split(r"\end{array}")[0]
    rows = re.findall(r"^\s*([789-])&([12-])&([0-9]+)&([0-9]+)&([0-9]*)(?:\\\\)?\s*$",
                      lines, re.M)
    need(len(rows) == 7, "local routing row count")
    terminals = {7, 8, 9}
    target = Counter((x, y) for x in range(3) for y in range(3, 7) if (x, y) != (0, 3))
    target.update([(0, 7), (3, 7), (3, 8), (4, 8), (5, 9), (6, 9)])
    required = set()
    for unused, declared, *cols in rows:
        trace, paired, through = Counter(), [], {}
        for c, digits in enumerate(cols, 1):
            if not digits:
                continue
            seq = list(map(int, digits))
            trace.update(edge(u, v) for u, v in zip(seq, seq[1:]))
            if seq[0] == seq[-1]:
                need(len(set(seq)) == len(seq) - 1 and len(seq) % 2 == 1, "residual cycle")
                internal = seq[1:]
            else:
                need(len(set(seq)) == len(seq), "repeated path vertex")
                need({seq[0], seq[-1]} < terminals, "path endpoints")
                paired.append((c, *edge(seq[0], seq[-1]), (len(seq) - 1) % 2))
                internal = seq[1:-1]
            for v in set(internal) & terminals:
                need(v not in through, "terminal used twice")
                through[v] = c
        need(trace == target, "edge multiplicities")
        if unused == "-":
            need(declared == "-" and not through, "unexpected internal terminal")
            need(len(paired) == 3, "missing turn")
            for c, a, b, w in paired:
                need(24 - a - b == c + 6, "wrong turn colour")
            required.add(tuple(w for *_, w in paired))
        else:
            e = int(unused)
            x, y = sorted(terminals - {e})
            need(paired == [(1, x, y, 0), (2, x, y, 1)], "path parity")
            need(through == {e: int(declared)}, "inactive terminal colour")
            required.add((e, int(declared)))
    need(required == {(0, 0, 1), (0, 1, 0), (7, 2), (8, 1), (8, 2), (9, 1), (9, 2)},
         "routing coverage")
    print("Seven colour routings verified, with all 17 edges in each.")


if __name__ == "__main__":
    verify(sys.argv[1])
