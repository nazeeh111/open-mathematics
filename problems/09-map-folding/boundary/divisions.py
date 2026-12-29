"""Replay the first-division theorem and explore later divisions.

The coordinates, cut numbers and charges all refer to the original order.
The exploration checks every allowed splitting cut on the examples. It is
a test of a proposed converse, not the polynomial decision algorithm.
"""
from functools import lru_cache

from chain_example import wind
from closure import ORDER_32, ORDER_46, ORDER_136, THREE_BLOCKS
from counterexamples import interior, support
from returns import ORDER_54, ORDER_56, probes, read
from wide_example import insert_copy
from windows import ORDER, check_charge


def divisions(path):
    """Return one matching and the distinct lists reached by any choices."""
    path.check_core()
    steps = tuple(path.charge)
    cuts = {x: {i: wind(path, i, x) for i in steps}
            for x in set(steps) | {j+1 for j in steps}}
    seen = {}

    @lru_cache(None)
    def visit(v):
        assert v and len(v) == len(set(v))
        assert all(cuts[i][h] == cuts[v[j-1]+1][h]
                   for j, i in enumerate(v) for h in v)
        if not any(path.direction[i] > 0 for i in v):
            return ()
        if len(v) == 2:
            i, j = v
            assert path.direction[i] == -path.direction[j]
            assert path.height[j] == path.height[i]+1
            assert path.charge[i] == -path.charge[j]
            assert interior(path, i, j) == 0
            assert probes(path, i, j) == (0, 0)
            seen[v] = []
            return ((i, j),)

        # Keep all coordinates of the parent until all returns are found.
        letters = {i: tuple(cuts[i+1][j] - cuts[i][j] for j in v) for i in v}
        answer = None
        seen[v] = []
        for k, x in enumerate(v):
            if len({cuts[x][j] - (j < x) for j in v}) != 1:
                continue
            stack, pieces = [], []
            order = v[k:] + v[:k]
            start = 0
            for end, i in enumerate(order, 1):
                d = letters[i]
                if any(d):
                    if stack and all(a == -b for a, b in zip(stack[-1], d)):
                        stack.pop()
                    else:
                        stack.append(d)
                if not stack:
                    pieces.append(order[start:end])
                    start = end
            assert not stack
            if len(pieces) == 1:
                continue
            seen[v].append(x)
            pairs = tuple(pair for w in pieces for pair in visit(tuple(sorted(w))))
            if answer is None:
                answer = pairs
        assert answer is not None, (path.n, v)
        return answer

    pairs = sorted(visit(steps))
    support(path, pairs)
    return pairs, seen


def delayed_split():
    """Joining several pieces before rotating can lose the charge test."""
    path = read(ORDER_32)
    steps = list(path.charge)
    assert len(steps) == 26
    retained = list(range(1, 27))
    for pivot, keep in ((4, list(range(16, 27))+[1, 2, 3]),
                        (3, [3]+list(range(16, 21))), (16, [20, 3])):
        order = sorted(retained, key=lambda i: (i < pivot, i))
        word = [steps[i-1] for i in order]
        assert len({wind(path, i, word[0])-(i < word[0]) for i in word}) == 1
        start = order.index(keep[0])
        assert order[start:start+len(keep)] == keep
        returns = [0]
        stack = []
        for k, x in enumerate(word, 1):
            d = tuple(wind(path, h, x+1)-wind(path, h, x) for h in word)
            if any(d):
                if stack and all(a == -b for a, b in zip(stack[-1], d)):
                    stack.pop()
                else:
                    stack.append(d)
            if not stack:
                returns.append(k)
        assert start in returns and start+len(keep) in returns and not stack
        retained = keep
    i, j = sorted(steps[k-1] for k in retained)
    assert (i, j) == (4, 22)
    assert path.height[j] == path.height[i]+1 and interior(path, i, j) == -2
    assert probes(path, i, j) == (-1, -1)
    print("Width 32. Deferring a division leaves steps 4 and 22 with interior charge -2.")


def replay():
    delayed_split()
    for path in (read(ORDER), read(ORDER_32), check_charge(), read(ORDER_46),
                 read(THREE_BLOCKS), read(ORDER_54), read(ORDER_56),
                 read(ORDER_136), read(insert_copy())):
        pairs, seen = divisions(path)
        if path.n == 136:
            assert (91, 93) in pairs
        print(f"Width {path.n}. {len(pairs)} mixed pairs, {len(seen)} distinct lists "
              f"containing a positive step. First choices {seen[tuple(path.charge)]}.")
        if path.n == 24:
            print(pairs)
            for v, xs in seen.items():
                if xs:
                    print(v, xs)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    replay()
