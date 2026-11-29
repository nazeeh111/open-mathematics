"""Screen both ends of the integer framing line for an unknotted band target."""
from collections import Counter
from itertools import product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "bands"))
from search import Band, add_one_band, band_paths, goeritz, normalize_crossing_labels
import regina
import snappy


def main():
    knot = snappy.Link("K11n36")
    normalize_crossing_labels(knot)
    for core in range(4):
        counts = Counter()
        twist_counts = Counter()
        for path in band_paths(knot,core):
            if len(path) != core+2:
                continue
            if path[-1].strand_label() in {s.strand_label() for s in path[1:-1]}:
                continue
            coords = [(s.crossing.label,s.strand_index) for s in path]
            a,z = path[0],path[-1]
            parity = int((a == a.oriented()) != (z == z.oriented()))
            for crossings in product((False,True), repeat=core):
                def surgery(n):
                    return add_one_band(knot,Band(coords,crossings,parity+2*n))
                def determinant(n):
                    return abs(int(goeritz(surgery(n))[0].matdet()))
                u,v = determinant(0),determinant(1)
                offsets = {x for x in (-u,u) if abs(x+134)==v}
                assert len(offsets)==1
                offset, = offsets
                counts["families"] += 1
                for unit in (-1,1):
                    n, rem = divmod(unit-offset,134)
                    if rem:
                        continue
                    target = surgery(n)
                    r = regina.Link.fromPD(target.PD_code(min_strand_index=1))
                    assert abs(int(goeritz(target)[0].matdet())) == 1
                    counts["det_one"] += 1
                    twist_counts[parity+2*n] += 1
                    if str(r.jones()) != '1':
                        counts["nonunit_jones"] += 1
                    else:
                        print("Follow up:",coords,crossings,parity+2*n,flush=True)
        print(core, dict(counts), sorted(twist_counts.items()),flush=True)


if __name__ == "__main__":
    main()
