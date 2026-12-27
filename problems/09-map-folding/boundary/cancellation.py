"""Certify the leaf shortcut and explicitly put the two weaves together.

Run with Python 3.10 or later. All indices in the output refer to the
original zero-based columns, including when a step is a turn.
"""
from functools import lru_cache
from itertools import combinations

from counterexamples import FIRST, SECOND, ROOT
from samples import EXAMPLES
from shortcuts import Path, physical

SAMPLES = EXAMPLES + [("first", 1, FIRST), ("second", 1, SECOND), ("root", 1, ROOT)]


def can_pair(path, i, j):
    rise = path.height[j] - path.height[i]
    return (path.charge[i] == -path.charge[j] and
            (rise == 1 or (path.height[i] % 2 == 1 and rise in (0, 2))))


def check_weave(path, matching):
    """Scan from left to right, closing only the innermost open pair."""
    mate = {}
    for i, j in matching:
        assert i < j and i not in mate and j not in mate and can_pair(path, i, j)
        mate[i], mate[j] = j, i
    pending = []
    for i in path.charge:
        if i not in mate:
            assert not pending and path.height[i] == 1
        elif i < mate[i]:
            pending.append(i)
        else:
            assert pending.pop() == mate[i]
    assert not pending
    return [i for i in path.charge if i not in mate]


def weave(path, exposed=None):
    """Construct a weave, optionally with just one uncovered step of given charge."""
    steps = list(path.charge)

    @lru_cache(None)
    def solve(start, stop, need):
        if start == stop:
            return () if need in ("any", "none") else None
        i = steps[start]
        if path.height[i] == 1 and need in ("any", path.charge[i]):
            tail = solve(start+1, stop, "any" if need == "any" else "none")
            if tail is not None:
                return tail
        for x in range(start+1, stop, 2):
            j = steps[x]
            if can_pair(path, i, j):
                left = solve(start+1, x, "none")
                if left is not None:
                    right = solve(x+1, stop, need)
                    if right is not None:
                        return ((i, j),) + left + right
        return None

    answer = solve(0, len(steps), "any" if exposed is None else exposed)
    assert answer is not None
    free = check_weave(path, answer)
    if exposed is not None:
        assert len(free) == 1 and path.charge[free[0]] == exposed
    return answer, free


def substitute(path, i, j, block, outer):
    inside, free = weave(block, exposed=outer.charge[i])
    outside, _ = weave(outer)

    def lift(k):
        if k == i:
            return i + free[0]
        return k if k < i else k+j-i

    answer = [(i+x, i+y) for x, y in inside] + [(lift(x), lift(y)) for x, y in outside]
    check_weave(path, answer)


def restriction(path, i, j):
    block = Path([row[i:j+2] for row in path.rows], -1)
    escapes, residues = {}, {}
    for k, below in path.desc.items():
        if not i <= k <= j:
            continue
        left = sorted(x for x in below if x < i)
        right = sorted(x for x in below if j < x)
        if left or right:
            escapes[k] = left, right
        imbalance = tuple(sum(path.charge[x] for x in side) for side in (left, right))
        assert imbalance == (path.crossing(k, i), -path.crossing(k, j+1))
        if any(imbalance):
            residues[k] = imbalance
    active = all(
        block.height[k] == int(block.direction[k] < 0)
        - 2*block.direction[k]*e*block.crossing(k, k)
        and sum(block.charge[x] for x in block.desc[k])
        == (-e if block.direction[k] > 0 else 0)
        for k, e in block.charge.items()
    )
    assert active == (not residues)
    return block, escapes, residues


def replacements(path, counts):
    path.check_core()
    leaves = [i for i, below in path.desc.items() if not below]
    for i, j in combinations(leaves, 2):
        block, escapes, residues = restriction(path, i, j)
        counts[0] += 1
        counts[1] += not residues
        if not i or j == path.n-2 or (i-j) % 2:
            continue
        rows = [row[:i+1] + row[j+1:] for row in path.rows]
        if not physical(rows):
            continue
        outer = Path(rows, path.direction[0])
        assert outer.height[i+1] == path.height[j+1] and i in outer.charge
        assert outer.direction[i] == -1
        outer.check_core()
        assert sum(block.charge.values()) == outer.charge[i]
        assert sum(path.charge.values()) == sum(outer.charge.values())
        for k in outer.charge:
            if k != i:
                old = k if k < i else k+j-i
                assert outer.charge[k] == path.charge[old]
                for cut in range(outer.n):
                    original = cut if cut <= i else cut+j-i
                    assert outer.crossing(k, cut) == path.crossing(old, original)
        if not residues:
            substitute(path, i, j, block, outer)
        yield i, j, escapes, residues


def replay():
    counts = [0, 0, 0]
    pairs = [0, 0]
    for label, sign, rows in SAMPLES:
        path = Path(rows, sign)
        weave(path)
        trials = list(replacements(path, pairs))
        passed = [(i, j, d) for i, j, d, r in trials if not r]
        extra = [t for t in passed if t[2]]
        print(f"{label}: {len(trials)} exterior, {len(passed)} balanced, "
              f"{len(extra)} balanced with outside descendants")
        counts[0] += len(trials)
        counts[1] += len(passed)
        counts[2] += len(extra)
        if label == "separated cuts":
            assert extra == [(10, 24, {22: ([0, 2, 6, 8], list(range(26, 45, 2)))})]
            assert any(i == 10 and j == 26 and residues == {22: (0, -1)}
                       for i, j, _, residues in trials)
        if label == "first":
            assert any(i == 14 and j == 22 and residues == {16: (1, -1)}
                       for i, j, _, residues in trials)
    assert counts == [138, 114, 10]
    print("Leaf pairs and active restrictions", *pairs)
    assert pairs == [2099, 1461]
    print("Shortcuts, substitutions and substitutions with outside descendants", *counts)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    replay()
