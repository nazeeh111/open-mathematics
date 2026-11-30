"""Identify the specified band target as an unoriented knot up to mirror."""
import json
from pathlib import Path

import regina
from spherogram import Link
from spherogram.links.bands.core import Band, add_one_band, normalize_crossing_labels

HERE = Path(__file__).resolve().parent


def main():
    knot = Link("K11n36")
    normalize_crossing_labels(knot)
    band = Band([(3, 3), (0, 3), (5, 1), (6, 2), (6, 3), (6, 0)],
                [True, True, False, True], -2)
    new = add_one_band(knot, band)
    assert new.is_planar() and len(new.link_components) == 1
    pds = [new.PD_code(), json.loads((HERE / "19nh_000055346.json").read_text())]
    certificate = json.loads((HERE / "move-paths.json").read_text())
    assert len(certificate) == len(pds) == 2
    regina.RandomEngine.reseedWithDefault()
    ends = []
    for pd, (initial, moves) in zip(pds, certificate):
        diagram = regina.Link.fromPD([[i+1 for i in row] for row in pd])
        assert diagram.countComponents() == 1
        complement = diagram.complement(True)
        assert complement.isoSig() == initial
        current = initial
        for (kind, index, axis), expected in moves:
            tri = regina.Triangulation3.fromIsoSig(current)
            edge = tri.edge(index)
            assert kind == "44" and tri.has44(edge, axis)
            assert tri.move44(edge, axis)
            current = tri.isoSig()
            assert current == expected
        ends.append(current)
        print(f"{len(moves)} legal 4-4 moves from {initial}")
    assert ends[0] == ends[1]
    print("Common ideal triangulation:", ends[0])


if __name__ == "__main__":
    main()
