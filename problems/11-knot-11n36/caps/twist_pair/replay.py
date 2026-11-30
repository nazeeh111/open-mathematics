"""Replay the grouping, twist diagrams and Floer values against the marked fillings."""

import json
from pathlib import Path

import regina
import snappy

from twist import alexander, marked_match, twist_on_component, unknot_component


DIRECTORY = Path(__file__).parent


def load_signatures():
    with (DIRECTORY.parent / "covering-results.jsonl").open() as f:
        return [
            row["sig"] for row in map(json.loads, f)
            if not row["obstructed"] and row["sig"].startswith(("y", "z"))
        ]


def from_signature(signature):
    return snappy.Link(regina.Link.fromSig(signature).pdData())


def confirm_group(signatures):
    reference = from_signature(signatures[0])
    exterior = reference.exterior()
    decorated = exterior.isometry_signature(of_link=True)
    unknot = unknot_component(reference)
    for signature in signatures:
        link = from_signature(signature)
        manifold = link.exterior()
        isometries = manifold.is_isometric_to(exterior, return_isometries=True)
        assert any(
            candidate.extends_to_link() and candidate.cusp_images()[unknot_component(link)] == unknot
            for candidate in isometries
        ), signature
        assert manifold.isometry_signature(of_link=True) == decorated
    print(f"{len(signatures)} diagrams share the marked exterior {decorated}", flush=True)
    return reference, unknot


def main():
    signatures = load_signatures()
    assert len(signatures) == 20
    reference, unknot = confirm_group(signatures)
    assert reference.linking_number() == 0
    assert alexander(reference.sublink(1 - unknot)) == "1"
    with (DIRECTORY / "twists.jsonl").open() as f:
        records = [row for row in map(json.loads, f) if "pd" in row]
    assert {row["turns"] for row in records} == {-3, -2, -1, 1, 2, 3}
    for row in records:
        turns = row["turns"]
        assert row["sig"] == signatures[0]
        original = twist_on_component(reference, unknot, turns)
        assert original.PD_code() == [tuple(crossing) for crossing in row["raw_pd"]]
        knot = snappy.Link(row["pd"])
        assert alexander(knot) == "1"
        exterior = knot.exterior()
        assert marked_match(exterior, original.exterior())
        filled = reference.exterior()
        filled.dehn_fill((1, -turns), unknot)
        assert marked_match(exterior, filled.filled_triangulation([unknot]))
        floer = knot.knot_floer_homology()
        assert floer["tau"] == floer["epsilon"] == floer["nu"] == 0
        print(f"Slope (1,{-turns}): Δ=1, τ=ε=ν=0, {len(knot.crossings)} crossings", flush=True)


if __name__ == "__main__":
    main()
