"""Cross-check the marked descent by direct substring searches.

Adapted from a separate automated review. This verifier reads the data
tables from the checked-in Lean source files and imports none of their
generators. It constructs the two marked reference words explicitly,
enumerates the shapes and surviving assignments, observes every reading
at its actual position, and checks the proposed state changes.

The parser targets this edition's tables and packing conventions. The
formal theorem has no dependency on this program.
"""

import ast
import itertools
import re
from collections import Counter, defaultdict
from functools import lru_cache
from pathlib import Path

if not __debug__:
    raise RuntimeError("Verification requires Python assertions. Run without -O.")

ROOT = Path(__file__).resolve().parent / "lean"


def fetch(module):
    return (ROOT / (module + ".lean")).read_text(encoding="utf8")


F = dict(zip("01234", ("01", "23", "4", "21", "0")))
H = dict(zip("01234", ("0000", "1011", "0011", "1101", "10")))
V = "ABCD"
tags = "abcde"
formula = "ABCDADC.CDADCBA"


def morph(q, s):
    return "".join(q[z] for z in s)


def expand(n, s="0"):
    for _ in range(n):
        s = morph(F, s)
    return s


def factors(s, k):
    return {s[i : i + k] for i in range(len(s) - k + 1)}


def mark(q, s):
    return tuple(
        (b, int(x), j == 0, j + 1 == len(q[x])) for x in s for j, b in enumerate(q[x])
    )


def decode(t, left=False):
    return "".join(str(z[1]) for j, z in enumerate(t) if z[2] or (not left and j == 0))


def raw(t):
    return "".join(z[0] for z in t)


def as_strings(arr):
    return tuple("".join(map(str, a)) for a in arr)


def block(src, name):
    t = src.split("private def " + name + "Block (i : Nat) : Nat :=")[1]
    t, config = t.split("def " + name + " (j : Nat) : Nat :=", 1)
    per, width = map(int, re.search(r"Block \(j / (\d+)\) >>> \((\d+) \*", config).groups())
    bits = re.findall(r"if i < (\d+) then|(0x[0-9a-f]+|\b0\b)", t)
    bits = iter(bits)

    def build():
        key, value = next(bits)
        if key:
            a, b = build(), build()
            return lambda i: a(i) if i < int(key) else b(i)
        num = int(value, 0)
        return lambda _: num

    at = build()
    assert next(bits, None) is None
    return lambda i: (at(i // per) >> (width * (i % per))) % (1 << width)


data = fetch("FamilyData")
state, offset, action, trim, order = (
    block(data, v) for v in ("stateKey", "adjust", "action", "attachment", "orders")
)
n = 2873


def unpack(x):
    colors = tuple((x >> (3 * i)) & 7 for i in range(8))
    assert max(colors) < 5
    pat = "".join(" 01234ABCD."[int(d, 16)] for d in reversed(hex(x >> 24)[2:]))
    assert pat.endswith(".") and " " not in pat and len(pat) <= 48
    assert any(len(p) > 1 for p in pat[:-1].split("."))
    return pat[:-1], colors


goals = [unpack(state(i)) for i in range(n)]
assert goals[0][0] == "AA" and len(set(goals)) == n


def guards(index):
    if index == 0:
        return ("*", "!", "!", "!")
    if index < n:
        p, cs = goals[index]
        return tuple(
            ("+" + str(cs[2 * i]) + str(cs[2 * i + 1])) if x in p else "!"
            for i, x in enumerate(V)
        )
    if index == n + 4:
        return ("*", "*", "1", "*")
    if index == n + 5:
        return ("1", "*", "*", "*")
    a, b = divmod(index - n, 2)
    ext = "?" + str(a) + str(b)
    return ("+" + str(1 - b) + str(a), ext, "+" + str(b) + str(1 - a), ext)


def packed(p, colors):
    digits = " 01234ABCD."
    return (int("".join(hex(digits.index(x))[2:] for x in (p + ".")[::-1]), 16) << 24) + sum(
        c << (3 * i) for i, c in enumerate(colors)
    )


def verify_hint(p, colors, hint):
    arg, i = divmod(hint, 4096)
    assert i < n
    if i == 0:
        row = p.split(".")[arg % 2]
        pos, sz = arg // 2 % 32, arg // 64
        assert (
            sz > 0
            and pos + 2 * sz <= len(row)
            and row[pos : pos + sz] == row[pos + sz : pos + 2 * sz]
        )
        return i
    target, need = goals[i]
    attach = trim(arg) if arg else 0
    changes = {}
    after = list(colors)
    for j, X in enumerate(V):
        val = (attach >> (12 * j)) & 4095
        l, r = [
            ("" if b % 8 == 0 else str(b % 8 - 1) + ("" if b < 8 else str(b // 8 - 1)))
            for b in (val % 64, val // 64)
        ]
        changes[X] = l + X + r
        if l:
            after[2 * j] = int(l[0])
        if r:
            after[2 * j + 1] = int(r[-1])
    assert "".join(changes.get(a, a) for a in target) == p and tuple(after) == need
    return i


@lru_cache(None)
def follow(p, colors):
    k = packed(p, colors)
    hint = action((k % 16777213 + offset(k % 2147483647 % 4940)) % 12296)
    child = verify_hint(p, colors, hint)
    # Bitflip control on a valid non-square edge
    if child and "bad" not in mutation:
        try:
            verify_hint(p, colors, hint ^ 1)
        except AssertionError:
            mutation["bad"] = (p, hint, hint ^ 1)
        else:
            raise ValueError("damaged transition accepted")
    return child


mutation = {}


class Layer:
    def __init__(self, q, W, cap, power):
        self.valid = lru_cache(maxsize=65536)(self._valid)
        self.domain = lru_cache(maxsize=None)(self._domain)
        self.reads = lru_cache(maxsize=None)(self._reads)
        self.q = q
        self.cap = cap
        tape = mark(q, expand(power))
        self.t, self.w = tape, raw(tape)
        self.anchor = {tags[i]: q[str(i)] for i in range(5)}
        self.first = {i: tags[a] for i, (_, a, b, _) in enumerate(tape) if b}
        self.count = Counter()
        self.chartkeys = set()
        self.chartrows = set()
        # Obtain all visible words and markings directly from the full reference word.
        runs = defaultdict(set)
        for k in range(1, W + 1):
            for i in range(len(tape) - k + 1):
                runs[self.w[i : i + k]].add(tape[i : i + k])
        frozen, left, right = set(), set(), set()
        begin, end = set(), set()
        self.cuts = {}
        for w, rows in runs.items():
            if len(w) == W:
                choices = {tuple(i for i, z in enumerate(row) if z[2]) for row in rows}
                assert len(choices) == 1 and () not in choices
                cuts = choices.pop()
                begin.add(w[: cuts[0]])
                end.add(w[cuts[-1] :])
            a = next((i for i in range(len(w)) if all(r[i][2] for r in rows)), len(w))
            b = next(
                (i + 1 for i in reversed(range(len(w))) if all(r[i][3] for r in rows)), 0
            )
            if a >= b:
                assert len(w) < W
                frozen.add(w)
            else:
                shared = {r[a:b] for r in rows}
                assert len(shared) == 1
                inner = shared.pop()
                assert decode(inner) and mark(q, decode(inner)) == inner
                left.add(w[:a])
                right.add(w[b:])
                self.cuts[w] = (a, len(w) - b)
        assert max(map(len, left)) + max(map(len, right)) < W
        old_t = 4 if q == F else 10
        old_stats = (
            len(factors(self.w, W)),
            len(begin),
            len(end),
            sum(len(factors(self.w, k)) for k in range(1, old_t)),
        )
        assert old_stats == ((13, 3, 6, 27) if q == F else (48, 9, 13, 194)), old_stats
        assert len(frozen) == (7 if q == F else 56)
        if q == F:
            assert frozen == {"0", "1", "2", "3", "10", "12", "30"}
        source = fetch("SourceCuts" if q == F else "BinaryCuts")
        for label, needed in [
            ("starts", left),
            ("ends", right),
            ("small", frozen),
            ("dictionary", factors(expand(power), W)),
        ]:
            chunk = (
                source.split(
                    "dictionary : Dictionary := " if label == "dictionary" else label + " := "
                )[1].split("]]", 1)[0]
                + "]]"
            )
            assert set(as_strings(ast.literal_eval(chunk))) == needed
        mins = [len(morph(q, expand(power - 5, a))) for a in F]
        assert min(mins) >= cap
        # Check that every marked width-cap window, including at the end of an iterate, is in the reference tape.
        windows = {tape[i : i + cap] for i in range(1 + len(tape) - cap)}
        pairs = factors(expand(5), 2)
        assert pairs == {"01", "04", "10", "12", "21", "23", "30", "34", "42"}
        assert all(factors(morph(F, p), 2) <= pairs for p in pairs)
        expected = set()
        for p in pairs:
            word = mark(q, expand(power - 5, p))
            expected.update(word[i : i + cap] for i in range(1 + len(word) - cap))
        assert windows == expected
        self.base = (
            sorted(frozen),
            sorted(l + t for l in left for t in tags if self.valid(l + t)),
            sorted(t + r for r in right for t in tags if self.valid(t + r)),
        )
        print(
            "Layer",
            W,
            "length",
            len(tape),
            "old stats",
            old_stats,
            "min blocks",
            mins,
            "absolute cap marked words",
            len(windows),
            "domains",
            list(map(len, self.base)),
        )
        replies = fetch("SourceReplies" if q == F else "BinaryReplies")
        self.lookup = block(replies, "slotMap")
        self.mod = 2161 if q == F else 5583
        self.rows = []
        for prev, skip, width, support, words in re.findall(
            r"⟨(true|false),(\d+),(\d+),(0x[0-9a-f]+|0),(\[.*?\])⟩", replies
        ):
            assert bool(int(skip)) == (prev == "true")
            self.rows.append(
                (int(skip), int(width), int(support, 0), as_strings(ast.literal_eval(words)))
            )
        assert len(self.rows) == (84 if q == F else 177)
        self.widths = [0]

    def occurrences(self, s):
        # Search concrete letters at all starts, then check whole-block anchors.
        if any(t in s for t in tags):
            anchors = []
            rawword = ""
            for x in s:
                if x in tags:
                    anchors.append((len(rawword), x))
                rawword += self.anchor.get(x, x)
        else:
            rawword = s
            anchors = []
        i = self.w.find(rawword)
        while i != -1:
            if all(self.first.get(i + j) == x for j, x in anchors):
                yield i
            i = self.w.find(rawword, i + 1)

    def _valid(self, s):
        return next(self.occurrences(s), None) is not None

    def _domain(self, g):
        if g == "!":
            return (("",), (), ())
        if g == "*":
            return self.base

        def allowed(s, kind):
            word = "".join(self.anchor.get(x, x) for x in s)
            if g == "1":
                return len(word) == 1
            a, b = g[1:]
            if g[0] == "+":
                return (kind == 2 or word[0] == a) and (kind == 1 or word[-1] == b)
            return all(
                self.valid(("" if kind == 2 else x) + s + ("" if kind == 1 else y))
                for x, y in ((a, b), (str(1 - int(a)), str(1 - int(b))))
            )

        return tuple(
            tuple(s for s in words if allowed(s, k)) for k, words in enumerate(self.base)
        )

    def _reads(self, s, prev, next_):
        # Fully concrete gap. Use every actual occurrence, with endpoint overlaps allowed across different gaps.
        hits = list(self.occurrences(s))
        assert hits
        L = len(self.anchor[s[0]]) if prev else 0
        R = len(self.anchor[s[-1]]) if next_ else 0
        w = sum(len(self.anchor.get(x, x)) for x in s)
        assert L + R <= w <= self.cap
        words = {decode(self.t[i + L : i + w - R], bool(L)) for i in hits}
        mask = sum(1 << i for i in hits)
        self.chartkeys.add((mask, L, R, w))
        idx = self.lookup(
            (mask % 4294967291 + 137 * L + 449 * R + 2467 * w) % self.mod
        ) % len(self.rows)
        self.chartrows.add(idx)
        skip, length, bits, proposed = self.rows[idx]
        assert (
            (skip, length) == (L, w - L - R)
            and mask & bits == mask
            and set(proposed) == words
        )
        if "" in words:
            self.count["empty gaps"] += 1
        if not L and any(i not in self.first for i in hits):
            self.count["partial initial"] += 1
        if len(words) > 1:
            self.count["multiple readings"] += 1
        if not L and any(i not in self.first for i in hits) and "partial" not in mutation:
            ix = next(i for i in hits if i not in self.first)
            actual = decode(self.t[ix : ix + w - R])
            wrong = decode(self.t[ix : ix + w - R], True)
            assert actual != wrong
            mutation["partial"] = (s, ix, actual, wrong)
        return tuple(words)

    def run(self, index):
        pat = goals[index][0] if index < n else formula
        gs = guards(index)
        children = set()
        for shape in range(16):
            self._run_shape(index, pat, gs, shape, children)
        return children

    def _run_shape(self, index, pat, gs, shape, children):
        self.count["shapes"] += 1
        slots = []
        templates = []
        for j, x in enumerate(V):
            plain, fr, ba = self.domain(gs[j])
            slots.extend([fr, ba] if shape & (1 << j) else [plain, ("",)])
        if not all(slots):
            self.count["empty domains"] += 1
            return
        # Represent every gap as literal chars and indices into the descriptor vector.
        for row in pat.split("."):
            gaps = [[]]
            live = []
            for x in row:
                if x in V:
                    k = V.index(x)
                    gaps[-1].append(2 * k)
                    if shape & (1 << k):
                        live.append(x)
                        gaps.append([2 * k + 1])
                else:
                    gaps[-1].append(x)
            templates.append((gaps, live))
        clips = [clip for gaps, _ in templates for clip in gaps]
        maxslot = [
            max(sum(len(self.anchor.get(x, x)) for x in s) for s in allowed)
            for allowed in slots
        ]
        largest = max(sum(1 if isinstance(x, str) else maxslot[x] for x in c) for c in clips)
        self.widths.append(largest)
        assert largest <= self.cap
        chosen = {i: items[0] for i, items in enumerate(slots) if len(items) == 1}
        for x in F:
            chosen[x] = x

        def value(t):
            return "".join(map(chosen.__getitem__, t))

        if any(all(v in chosen for v in c) and not self.valid(value(c)) for c in clips):
            self.count["impossible constants"] += 1
            return
        # The order hint can only affect search cost. Check it spans every free slot after treating singletons as fixed.
        seq = [
            int(v, 16) - 1
            for v in hex((order(index) >> (shape * 32)) % 2**32)[2:][::-1]
            if v != "0"
        ]
        missing = {k for k in range(8) if k not in chosen}
        assert set(seq) == missing and len(seq) == len(missing), (
            index,
            shape,
            seq,
            missing,
        )
        if len(seq) >= 2 and len(slots[seq[-1]]) <= len(slots[seq[-2]]):
            seq[-2], seq[-1] = seq[-1], seq[-2]
            self.count["different order"] += 1
        # Check fully specified pieces as soon as possible.
        parts = []
        assigned = set(chosen)
        for v in seq:
            assigned.add(v)
            todo = set()
            for clip in clips:
                t = []
                for x in clip + [None]:
                    if x in assigned:
                        t.append(x)
                    else:
                        if v in t and len(t) > 1:
                            todo.add(tuple(t))
                        t = []
            parts.append(sorted(todo, key=lambda a: (-len(a), str(a))))

        def branch(depth):
            if depth == len(seq):
                self.count["successful assignments"] += 1
                colors = tuple(
                    (
                        tags.index(chosen[j][0 if j % 2 else -1])
                        if shape & (1 << (j // 2))
                        else 0
                    )
                    for j in range(8)
                )
                projected = []
                for gaps, live in templates:
                    assert live, (index, shape, pat, chosen)
                    choices = [
                        self.reads(value(c), j > 0, j < len(live)) for j, c in enumerate(gaps)
                    ]
                    projected.append(
                        [
                            "".join(a + v for a, v in zip(r, live + [""]))
                            for r in itertools.product(*choices)
                        ]
                    )
                for pair in itertools.product(*projected):
                    self.count["combinations"] += 1
                    children.add(follow(".".join(pair), colors))
                return
            v = seq[depth]
            tests = parts[depth]
            for candidate in slots[v]:
                chosen[v] = candidate
                for piece in tests:
                    if not self.valid(value(piece)):
                        break
                else:
                    branch(depth + 1)

        branch(0)

    def summary(self):
        print(
            "Max theoretical assigned width",
            max(self.widths),
            "unique keys",
            len(self.chartkeys),
            "used rows",
            len(self.chartrows),
            "counts",
            dict(self.count),
        )


def closure(start, edges):
    reached = set(start)
    stack = list(start)
    while stack:
        for v in edges[stack.pop()]:
            if v not in reached:
                reached.add(v)
                stack.append(v)
    return reached


if __name__ == "__main__":
    f = Layer(F, 3, 44, 14)
    h = Layer(H, 10, 100, 13)
    ed = {}
    for i in range(n):
        ed[i] = f.run(i)
    square = closure([0], ed)
    f.summary()
    print("square", len(square), flush=True)
    direct = set()
    for i in range(n, n + 6):
        added = h.run(i)
        direct.update(added)
        print("binary case", i - n, "distinct successors", len(added), flush=True)
    h.summary()
    further = closure(direct | square, ed) - square - direct
    stats = len(square), len(direct - square), len(further), follow.cache_info().currsize
    print("stats", stats, "mutations caught", mutation)
    assert stats == (77, 577, 2219, 9836)
    assert mutation.keys() == {"bad", "partial"}
    assert (len(f.chartrows), len(h.chartrows)) == (84, 177)
    assert (f.count["successful assignments"], h.count["successful assignments"]) == (
        4156,
        3077,
    )
    assert (f.count["combinations"], h.count["combinations"]) == (6228, 6072)
    assert square | direct | further == set(range(n))
    print("All assignments and both controls passed.")
