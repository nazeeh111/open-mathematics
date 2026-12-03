"""Generate polygonal-cone test inputs from the unresolved signed kernels."""

import sys
from itertools import chain
from pathlib import Path
from runpy import run_path

base = Path(__file__).parent
g = run_path(str(base / "rank5-cell-glue.py"))
normalize = run_path(str(base / "capcompat_templates.py"))["normalize"]


def templates(log, ids):
    templates = {}
    for i, k, fam in g["concrete_cores"](log):
        if i not in ids:
            continue
        n = 1 + max(max(a, b) for a, b, _ in k)
        for cells, axes, faces in g["mesh_models"](k, fam):
            strips = []
            for j in range(n, len(cells), 2):
                c, d = map(set, cells[j : j + 2])
                f = c & d
                (mid,) = f - set(chain.from_iterable(axes))
                poles = sorted(f - {mid})
                ends = sorted(c ^ d)
                strips.append((mid, *poles, *ends))
            key = normalize(faces, strips, axes)
            templates.setdefault(key, set()).add(i)
    return templates


if __name__ == "__main__":
    for (f, s, a), indices in sorted(
        templates(sys.argv[1], set(map(int, sys.argv[2:]))).items()
    ):
        print(min(indices), len(f), len(s), *(v for row in (*f, *s, *a) for v in row))
