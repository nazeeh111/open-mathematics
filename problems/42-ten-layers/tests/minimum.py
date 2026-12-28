"""Smallest sets of inputs testing every pair of final layers.

Use one-based pairs in files. Internally bit zero is wire one.
Checkpoints store concrete two-layer endings, never a solver's verdict.
"""
import argparse
import json
import os
from functools import lru_cache
from pathlib import Path
from tempfile import NamedTemporaryFile

from unrestricted import goal, legal, require, simulate, solve


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def cover(errors):
    """One minimum hitting set for a collection of nonempty failure masks."""
    rows = []
    for mask in sorted(set(errors), key=lambda m: (m.bit_count(), m)):
        require(mask > 0, "empty failure set")
        if not any(x & mask == x for x in rows):
            rows.append(mask)

    @lru_cache(maxsize=4096)
    def rec(left):
        if not left:
            return 0
        if len(left) == 1:
            return left[0] & -left[0]
        first, *rest = left
        # Choices hitting the same remaining rows are interchangeable.
        seen = set()
        best = None
        for i in bits(first):
            bit = 1 << i
            nxt = tuple(m for m in rest if not m & bit)
            if nxt in seen:
                continue
            seen.add(nxt)
            attempt = rec(nxt) | bit
            if best is None or attempt.bit_count() < best.bit_count():
                best = attempt
                if not nxt:
                    break
        return best

    return rec(tuple(rows))


def column_masks(n, words):
    cols = [bytearray((len(words) + 7) // 8) for _ in range(n)]
    for t, x in enumerate(words):
        for i in bits(x):
            cols[i][t >> 3] |= 1 << (t & 7)
    return [int.from_bytes(col, "little") for col in cols]


class Family:
    def __init__(self, n, words):
        words = sorted(set(words))
        require(1 <= n <= 18 and all(0 <= x < 1 << n for x in words), "invalid words")
        self.n = n
        self.xs = [x for x in words if x != goal(n, x)]
        self.input = column_masks(n, self.xs)
        self.target = column_masks(n, [goal(n, x) for x in self.xs])

    def selected(self, mask):
        return [self.xs[t] for t in bits(mask)]

    def failures(self, ending):
        require(len(ending) == 2, "two matchings required")
        legal(self.n, ending)
        cols = self.input.copy()
        for layer in ending:
            for i, j in layer:
                cols[i], cols[j] = cols[i] & cols[j], cols[i] | cols[j]
        diff = 0
        for x, y in zip(cols, self.target):
            diff |= x ^ y
        return diff

    def alternative(self, sample):
        """Find a pair sorting the sample but failing somewhere else.

        Make one record for a last-layer edge or idle and the earlier
        partners of its endpoints. Try every record failing a test on
        the full family, then complete it with any compatible records.
        """
        n, inp, target = self.n, self.input, self.target
        if sample == (1 << len(self.xs)) - 1:
            return None
        after = [[(inp[i] & inp[a] if i <= a else inp[i] | inp[a])
                  for a in range(n)] for i in range(n)]
        rows, bad = [], []
        at = [0] * n
        request = [[0] * n for _ in range(n)]

        def insert(i, j, mates, error):
            if error & sample:
                return
            k = len(rows)
            if error:
                bad.append(k)
            for w, a in mates:
                request[w][a] |= 1 << k
                request[a][w] |= 1 << k
            at[i] |= 1 << k
            at[j] |= 1 << k
            rows.append((i, j, mates))

        for i in range(n):
            for a, x in enumerate(after[i]):
                insert(i, i, ((i, a),), x ^ target[i])
                for j in range(i + 1, n):
                    for b, y in enumerate(after[j]):
                        if (a == j or b == i) and not (a == j and b == i):
                            continue
                        if a == b:
                            continue
                        error = ((x & y) ^ target[i]) | ((x | y) ^ target[j])
                        insert(i, j, ((i, a), (j, b)), error)

        if not bad:
            return None
        declared = []
        for options in request:
            mask = 0
            for z in options:
                mask |= z
            declared.append(mask)

        def extend(free, live, k):
            i, j, mates = rows[k]
            left = free & ~(1 << i | 1 << j)
            if not left:
                return [k]
            live &= ~(at[i] | at[j])
            for w, a in mates:
                live &= ~(declared[w] | declared[a]) | request[w][a]
            pool = min((live & at[p] for p in bits(left)), key=int.bit_count)
            for z in bits(pool):
                tail = extend(left, live, z)
                if tail is not None:
                    return [k] + tail
            return None

        for k in bad:
            use = extend((1 << n) - 1, (1 << len(rows)) - 1, k)
            if use is not None:
                first = {(min(i, a), max(i, a)) for t in use for i, a in rows[t][2] if i != a}
                last = [(rows[t][0], rows[t][1]) for t in use if rows[t][0] != rows[t][1]]
                ending = [sorted(first), sorted(last)]
                err = self.failures(ending)
                require(err and not err & sample, "incorrect alternative")
                return ending
        return None

    def minimum(self, witnesses, save=None):
        """Refine a lower bound using concrete counterexamples."""
        masks = [self.failures(w) for w in witnesses]
        require(all(masks), "checkpoint contains a correct ending")

        def refute(sample):
            z = solve(self.n, self.selected(sample))
            if z is None:
                return None, None
            err = self.failures(z)
            require(not err & sample, "sample solver failure")
            if err:
                return z, None
            return self.alternative(sample), z

        all_words = (1 << len(self.xs)) - 1
        while True:
            sample = cover(masks)
            candidate, answer = refute(sample)
            if candidate is None:
                return sample, answer
            diff = self.failures(candidate)
            # Prefer failures on few words. Keeping all previous successes
            # makes each replacement strictly stronger as a hitting condition.
            if len(self.xs) <= 96:
                for i in bits(diff):
                    bit = 1 << i
                    if not diff & bit:
                        continue
                    larger = (all_words ^ diff) | bit
                    replacement, _ = refute(larger)
                    if replacement is not None:
                        candidate = replacement
                        diff = self.failures(candidate)
                        require(diff and not diff & larger, "invalid refinement")
            masks.append(diff)
            witnesses.append(candidate)
            if save is not None:
                save(witnesses)


def read_layers(n, path, count=None):
    lines = path.read_text(encoding="utf-8").splitlines()
    if count is not None:
        require(0 <= count <= len(lines), "prefix length")
        lines = lines[:count]
    rows = [[tuple(int(i) - 1 for i in e.split(",")) for e in line.split()]
            for line in lines]
    legal(n, rows)
    return rows


def image(n, rows):
    # Keep one original input per cut word at every step.
    data = {x: x for x in range(1 << n)}
    for row in rows:
        data = {simulate(x, [row]): raw for x, raw in data.items()}
    return data


def export(rows):
    return [[[i+1, j+1] for i, j in row] for row in rows]


def checkpoint(path, n, rows):
    header = dict(format="two-layer-tests-1", wires=n, prefix=export(rows))
    old = []
    if path is not None and path.exists():
        saved = json.loads(path.read_text())
        require(set(saved) == set(header) | {"endings"}, "bad checkpoint")
        require(all(saved[key] == x for key, x in header.items()), "prefix mismatch")
        for z in saved["endings"]:
            old.append([[(i-1, j-1) for i, j in layer] for layer in z])

    def save(witnesses):
        if path is None:
            return
        data = dict(header, endings=[export(z) for z in witnesses])
        with NamedTemporaryFile(mode="w", dir=path.parent, delete=False) as tmp:
            json.dump(data, tmp, separators=(",", ":"))
            tmp.write("\n")
        os.replace(tmp.name, path)
    return old, save


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("n", type=int)
    ap.add_argument("file", type=Path)
    ap.add_argument("--layers", type=int)
    ap.add_argument("--state", type=Path, help="optional resumable checkpoint")
    a = ap.parse_args()
    require(1 <= a.n <= 18, "width from 1 through 18 required")
    if a.state is not None:
        require(not a.state.is_symlink() and a.state.resolve() != a.file.resolve(),
                "choose a dedicated checkpoint file")
    rows = read_layers(a.n, a.file, a.layers)
    witnesses, save = checkpoint(a.state, a.n, rows)
    data = image(a.n, rows)
    family = Family(a.n, data)
    test, ending = family.minimum(witnesses, save)
    xs = family.selected(test)
    print(json.dumps(dict(wires=a.n, layers=len(rows), cut_words=len(data),
                          minimum=len(xs), inputs=[data[x] for x in xs],
                          cut_tests=xs, counterexamples=len(witnesses),
                          ending=export(ending) if ending else None)))


if __name__ == "__main__":
    main()
