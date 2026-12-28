"""Reproduce the colouring examples and test other five-layer openings."""
import argparse
from itertools import combinations, product
from pathlib import Path

HERE = Path(__file__).resolve().parent


def require(test, message):
    if not test:
        raise ValueError(message)


def ties(rows, colours):
    """Count equal pairs before each gate, following the colours as they move."""
    count = 0
    y = list(colours)
    for row in rows:
        for i, j in row:
            count += y[i] == y[j]
            if y[i] > y[j]:
                y[i], y[j] = y[j], y[i]
    return count


def find(rows, bound):
    """A complete search below the given threshold on a three-letter alphabet."""
    pairs = rows[0]
    rest = sorted(set(range(18)) - {i for p in pairs for i in p})
    strict = ((0, 1), (0, 2), (1, 2))
    same = ((0, 0), (1, 1), (2, 2))
    for initial in range(bound):
        for hits in combinations(range(len(pairs)), initial):
            for assignment in product(range(3), repeat=len(pairs) + len(rest)):
                state = [0] * 18
                for k, (i, j) in enumerate(pairs):
                    state[i], state[j] = (same if k in hits else strict)[assignment[k]]
                for i, v in zip(rest, assignment[len(pairs):]):
                    state[i] = v
                if initial + ties(rows[1:], state) < bound:
                    require(ties(rows, state) < bound, "witness")
                    return state
    return None


def free_counts(rows):
    """For the separating example, maximize variables routed without meeting.

    The symbols are 0 for a fixed zero, 1 for a variable and 2 for a fixed
    one. After a first comparison the possibilities are 00, 01, 02, 12, 22.
    """
    require(all(len(row) == 9 for row in rows), "full layers")
    best = [0] * len(rows)
    for count in range(9, 5, -1):
        for active in combinations(range(9), count):
            slots = [((0, 1), (1, 2)) if k in active else ((0, 0), (0, 2), (2, 2))
                     for k in range(9)]
            for entries in product(*slots):
                state = [0] * 18
                for (i, j), (a, b) in zip(rows[0], entries):
                    state[i], state[j] = a, b
                best[0] = max(count, best[0])
                for t, row in enumerate(rows[1:], 1):
                    if any(state[i] == state[j] == 1 for i, j in row):
                        break
                    for i, j in row:
                        if state[i] > state[j]:
                            state[i], state[j] = state[j], state[i]
                    best[t] = max(count, best[t])
                if best[-1] == count:
                    return best
    raise ValueError("no six-variable example")


def examples():
    from check import check, read_network

    row = read_network(HERE / "one.txt", 18, 5)
    require(len({p for r in row for p in r}) == 45, "distinct comparisons")
    require(find(row, 1) is None, "strict assignment")
    sample = tuple(map(int, "000000211121211222"))
    require(ties(row, sample) == 1, "one equal comparison")
    require(free_counts(row) == [9, 9, 8, 7, 6], "free variables")
    print("Minimum one equal comparison. Independent counts 9, 9, 8, 7, 6.", flush=True)
    rows = read_network(HERE / "strict.txt", 18, 13)
    require(sum(map(len, rows)) == 114, "comparison count")
    require(ties(rows[:8], [i // 6 for i in range(18)]) == 0, "eight strict layers")
    check(18, rows)


if __name__ == "__main__":
    import sys

    sys.path.insert(0, str(HERE.parent))
    from check import parse_rows

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("path", type=Path)
    args = parser.parse_args()
    opening = parse_rows(args.path.read_text(encoding="ascii").splitlines()[:5], 18, 5)
    witness = find(opening, 2)
    if witness is None:
        print("Inconclusive. Every assignment gives at least two equal comparisons.")
    else:
        print("Five more layers impossible. Colours on wires 1 to 18",
              "".join(map(str, witness)), "equal comparisons", ties(opening, witness))
