"""Transfer rows for the elementary quotient of the free-product kernel."""

from collections import deque
from pathlib import Path
from random import Random
import argparse
import struct
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from oracle import Basis, mul


class Transfers:
    def __init__(self):
        self.B = B = Basis()
        self.n = len(B.chords)
        self.edge = [
            [self.chord_vector(B.traverse(i, s)[1]) for s in "xad"]
            for i in range(len(B.group))
        ]
        cyc = {}
        for i, g in enumerate(B.group):
            h = mul(g, g)
            if h != B.group[0] and mul(h, h) == B.group[0]:
                ids = tuple(sorted([i, B.ids[h], B.ids[mul(h, g)]]))
                if ids not in cyc:
                    cyc[ids] = i
        self.subgroups = list(cyc.values())

    @staticmethod
    def chord_vector(chords):
        v = 0
        for c in chords:
            v ^= 1 << (abs(c) - 1)
        return v

    def rows(self, q, edge=None):
        B = self.B
        edge = self.edge if edge is None else edge
        g = B.group[q]
        h = mul(g, g)
        hs = (g, h, mul(g, h))
        orbit = [-1] * len(B.group)
        reps = []
        tr = []
        for i, x in enumerate(B.group):
            if orbit[i] >= 0:
                continue
            a, b, c = [B.ids[mul(s, x)] for s in hs]
            pos = len(reps)
            for z in (i, a, b, c):
                orbit[z] = pos
            reps.append(i)
            tr.append(
                [edge[i][j] ^ edge[a][j] ^ edge[b][j] ^ edge[c][j] for j in range(3)]
            )
        assert len(reps) == 3840
        potentials = [None] * len(reps)
        potentials[0] = 0
        queue = deque([0])
        out = []
        while queue:
            i = queue.popleft()
            for j, y0 in enumerate(B.next[reps[i]]):
                y = orbit[y0]
                w = potentials[i] ^ tr[i][j]
                if potentials[y] is None:
                    potentials[y] = w
                    queue.append(y)
                else:
                    out.append(w ^ potentials[y])
        assert len(out) == 7681
        return out


def seed(T, out, count, per):
    groups = list(T.subgroups)
    rng = Random(2049)
    rng.shuffle(groups)
    n = T.n
    total = count * per
    stride = 8 * ((n + 63) // 64)
    with out.open("wb") as f:
        f.write(struct.pack("<II", n, total))
        for g in groups[:count]:
            rows = T.rows(g)
            # Punctured polygons may yield zero transfer; sample only actual
            # nonzero cycles, choosing indices before any elimination.
            nonzero = [v for v in rows if v]
            for v in rng.sample(nonzero, per):
                f.write(v.to_bytes(stride, "little"))
    print(f"sample={total} groups={count} of {len(groups)}, width={n}", flush=True)


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("out", type=Path)
    ap.add_argument("--count", type=int, default=64)
    ap.add_argument("--per", type=int, default=550)
    args = ap.parse_args()
    seed(Transfers(), args.out, args.count, args.per)
