"""Replay marked identifications for the two unnamed leads and a volume collision."""

import json
from pathlib import Path

import snappy
from spherogram.links.bands.core import Band, add_one_band, normalize_crossing_labels

from check import marked_isometry


def main():
    cases = json.loads(Path(__file__).with_name("cases.json").read_text())
    assert set(cases) == {"K13n341", "K13n529", "K15n84319", "16n281165"}
    for name, case in cases.items():
        candidate = snappy.Link(case["pd"]).exterior()
        reference = snappy.Manifold(case["census_triangulation"])
        peripheral, failure = marked_isometry(candidate, reference)
        assert peripheral is not None and not failure
        assert candidate.isometry_signature(of_link=True) == case["marked_signature"]
        assert reference.isometry_signature(of_link=True) == case["marked_signature"]
        volume_error = abs(candidate.high_precision().volume() - reference.high_precision().volume())
        assert volume_error < 1e-45
        print(name, peripheral, "high-precision volume error", volume_error)

    a, b = (cases[name] for name in ("K13n341", "K13n529"))
    assert a["marked_signature"] != b["marked_signature"]
    m, n = [snappy.Manifold(row["census_triangulation"]) for row in (a, b)]
    assert marked_isometry(m, n) == (None, False)
    assert abs(m.high_precision().volume() - n.high_precision().volume()) < 1e-45
    print("K13n341 and K13n529 have matching numerical volumes and distinct marked exteriors.")

    directory = Path(__file__).parent
    with (directory / "unmatched-18.jsonl").open() as f:
        rows = [json.loads(line) for line in f]
    witness = next(
        row for row in rows if row["source"] == "atlas-wide.jsonl" and row["line"] == 885
    )
    knot = snappy.Link("K11n36")
    assert knot.PD_code() == [tuple(crossing) for crossing in witness["input_pd"]]
    normalize_crossing_labels(knot)
    band = Band(
        [tuple(port) for port in witness["band"]],
        witness["strand_under_band"],
        witness["half_twists"],
    )
    banded = add_one_band(knot, band)
    assert banded.PD_code() == [tuple(crossing) for crossing in witness["banded_pd"]]
    assert len(banded.link_components) == 1
    target = banded.exterior()
    match, foil = [
        snappy.Link(json.loads((directory / f"{name}.json").read_text())).exterior()
        for name in ("19nh_000055346", "19nh_000055347")
    ]
    peripheral, failure = marked_isometry(target, match)
    assert peripheral is not None and not failure
    assert target.isometry_signature(of_link=True) == match.isometry_signature(of_link=True)
    assert target.isometry_signature(of_link=True) != foil.isometry_signature(of_link=True)
    assert marked_isometry(target, foil) == (None, False)
    volume_error = abs(target.high_precision().volume() - match.high_precision().volume())
    assert volume_error < 1e-45
    assert abs(match.high_precision().volume() - foil.high_precision().volume()) < 1e-45
    print("11n36 band to 19nh_000055346 verified", peripheral, "volume error", volume_error)


if __name__ == "__main__":
    main()
