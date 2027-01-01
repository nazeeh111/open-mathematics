"""Backward checks at the unresolved one-arm positions."""

from collections import Counter, defaultdict
from functools import cache

from panels import cover, panel, pure
from profiles import I, J, P, alphabet, bits, bridge, cells, concat, enc, join_mask, six
from wheels import auxiliary


@cache
def precalc(x):
    image = [0] * len(six)
    for i in range(1, len(six)):
        for j in bits(concat(x, 1 << i)):
            image[j] |= 1 << i
    return tuple(image)


class Machine:
    def __init__(self, atoms):
        self.atoms = atoms
        self.proves = cache(self._proves)
        self.short = cache(self._short)
        self.columns = tuple(
            {
                (c, ty == "a", ty == "a" and col == I, precalc(concat(m, col)))
                for ty, c, m in atoms
                for col in (I, P)
            }
        )

    def _proves(self, target, length, cost, mixed):
        # Obligations on the next suffix. The flags are minimum remaining
        # length, minimum weight, must include a nonleaf, cannot begin with J.
        known = defaultdict(set)
        queue = []

        def offer(t, state):
            if any(q & t == q for q in known[state]):
                return
            known[state] = {q for q in known[state] if t & q != t}
            known[state].add(t)
            queue.append((t, state))

        offer(target, (length, cost, mixed, False))
        for t, state in queue:
            if t not in known[state]:
                continue
            need, weight, other, ban = state
            if need <= 1:
                for ty, c, m in self.atoms:
                    if c >= weight and ((not other and not ban) or ty != "a"):
                        assert t & m, (cells(target), cells(t), ty, m, state)
            for c, leaf, stop, inv in self.columns:
                if ban and leaf:
                    continue
                offer(
                    join_mask(t, inv),
                    (max(0, need - 1), max(0, weight - c), other and leaf, stop),
                )
        return len(queue)

    def _short(self, target, weight):
        # All nonpure words of one or two stations missing a test.
        misses = []
        for ty, c, m in self.atoms:
            if ty != "a" and c >= weight and not m & target:
                misses.append(((ty, m),))
            for step in ("", "p"):
                before = join_mask(target, precalc(concat(m, P if step else I)))
                for uy, d, n in self.atoms:
                    if ty == uy == "a" or c + d < weight:
                        continue
                    if not before & n:
                        misses.append(((ty, m), step, (uy, n)))
        return tuple(misses)


def rewrite(expr, substitution):
    out = []
    for token in expr:
        if token == "h":
            out.extend(substitution)
        elif isinstance(token, tuple):
            out.append(rewrite(token, substitution))
        else:
            out.append(token)
    return tuple(out)


def certify(remain, safe):
    atoms = alphabet()
    # Every actual bridge supplies at least one of these three matchings.
    # For nonpure cores prove the pullback. For pure n=3 use the common
    # degree-five center. At n=4 use an ordinary product. At n>=5 the
    # original forest calculation supplies one of the 203 safe tables.
    weak = enc(["0345", "04", "1324"])
    pre = sum(1 << i for i, b in enumerate(bridge) if b & weak)
    print(
        "Auxiliary bridge test",
        cells(pre),
        Machine(tuple(atoms)).proves(pre, 1, 3, True),
        flush=True,
    )
    assert len(safe) == 203 and all(s & weak for s in safe)
    q = J
    for _ in range(3):
        q = concat(concat(q, P), J)
    assert join_mask(q, bridge) & weak
    auxiliary()
    stronger = []
    for ty, c, m in atoms:
        if ty != "k" or weak & m:
            stronger.append((ty, c, m))
        else:
            stronger.extend((ty, c, m | 1 << i) for i in bits(weak))
    machine = Machine(tuple(stronger))
    summary = Counter()
    seen = set()

    def recur(flags, output, expr, arm, depth=0):
        assert depth <= 2
        key = (flags, output, expr, arm)
        if key in seen:
            return
        seen.add(key)
        unknown = sum(
            1 << i
            for i in range(1, len(six))
            if panel(2, flags, expr, 1 << i)[-1]() & output
        )
        summary["max-depth"] = max(summary["max-depth"], depth)
        weight = 2 if arm else 3
        if not arm:
            for n in range(3, 10):
                concrete = rewrite(expr, tuple(pure(n)))
                count, bad = cover(2, flags, concrete, {output})
                assert not bad, ("pure", n, flags, expr, cells(unknown), bad)
                summary.update(count)
        machine.proves(unknown, 3, weight, True)
        for short in machine.short(unknown, weight):
            opaque = [s for s in short if isinstance(s, tuple) and s[0] != "a"]
            assert len(opaque) == 1, (short, expr, flags)
            ty, m = opaque[0]
            if len(short) == 1:
                sub = ("h",)
            else:
                start, step, end = short
                sub = tuple(
                    ("a" if start[0] == "a" else "h")
                    + step
                    + ("a" if end[0] == "a" else "h")
                )
            exposed = rewrite(expr, sub)
            count, bad = cover(2, flags, exposed, {output}, secret=m)
            if not bad:
                summary.update(count)
                continue
            assert ty == "k", (expr, flags, cells(output), cells(unknown), short)
            recur(flags, output, rewrite(exposed, (("h",),)), False, depth + 1)

    for f, goal in sorted(remain):
        recur(f, enc(goal), ("h",), True)
    print("Cases", len(seen), "inverse searches", machine.proves.cache_info())
    print("Exposure counts", dict(summary))
