"""Positive-hint LRAT checker for the supplied clausal refutations.

The CNF is supplied by the caller. Deleted clauses may be retained, since
each accepted addition follows from earlier clauses by unit propagation.
No negative (RAT) hints are supported or needed.
"""
import sys
from pathlib import Path


def verify(clauses, variables, proof):
    known = dict(enumerate(clauses, 1))
    last = len(clauses)
    additions = hints = 0
    finished = False
    for line_no, line in enumerate(proof, 1):
        if finished:
            raise ValueError("data after contradiction")
        row = line.split()
        if len(row) >= 2 and row[1] == b"d":
            continue
        label = int(row[0])
        if label <= last or row[-1] != b"0":
            raise ValueError(f"bad label or delimiter at line {line_no}")
        last = label
        sep = row.index(b"0", 1)
        new = tuple(map(int, row[1:sep]))
        if not all(0 < abs(lit) <= variables for lit in new):
            raise ValueError("literal out of range")
        # This set contains the literals assumed or deduced false.
        false = set(new)
        conflict = False
        for index in map(int, row[sep+1:-1]):
            if conflict or index <= 0 or index not in known:
                raise ValueError(f"invalid hint {index} at line {line_no}")
            hints += 1
            unit = 0
            for lit in known[index]:
                if lit in false:
                    continue
                if unit and unit != lit:
                    raise ValueError(f"nonunit hint {index} at line {line_no}")
                unit = lit
            if unit:
                false.add(-unit)
            else:
                conflict = True
        if not conflict:
            raise ValueError(f"no contradiction for clause {label}")
        known[label] = new
        additions += 1
        finished = not new
    if not finished:
        raise ValueError("missing empty clause")
    return additions, hints


if __name__ == "__main__":
    with Path(sys.argv[1]).open("rb") as stream:
        header = stream.readline().split()
        if header[:2] != [b"p", b"cnf"]:
            raise ValueError("expected DIMACS")
        n, m = map(int, header[2:])
        cnf = []
        for line in stream:
            clause = tuple(map(int, line.split()))
            if clause[-1] != 0 or any(not 0 < abs(x) <= n for x in clause[:-1]):
                raise ValueError("bad input clause")
            cnf.append(clause[:-1])
        if len(cnf) != m:
            raise ValueError("bad clause count")
    with Path(sys.argv[2]).open("rb") as stream:
        print(verify(cnf, n, stream))
