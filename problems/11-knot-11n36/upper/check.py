"""A smooth punctured Klein bottle, given by two saddles ending at the unknot."""
from spherogram import Link
from spherogram.links.bands.core import Band, add_one_band, normalize_crossing_labels
import regina


def main():
    knot = Link("K11n36")
    for ends in [[(6,1),(10,0)], [(6,2),(0,2)]]:
        normalize_crossing_labels(knot)
        knot = add_one_band(knot, Band(ends, [], 0))
        assert knot.is_planar() and len(knot.link_components) == 1
    cap = regina.Link.fromPD(knot.PD_code(min_strand_index=1))
    while cap.simplifyExhaustive(0,1):
        pass
    assert cap.size() == 0 and cap.countComponents() == 1
    print("Two one-component band surgeries followed by Reidemeister moves to one unknot.")


if __name__ == "__main__":
    main()
