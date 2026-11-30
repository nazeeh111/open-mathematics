"""Twist a link about a component without self-crossings in the projection."""

import argparse
import json
from pathlib import Path

import regina
import snappy
from spherogram.links.links_base import Crossing, Strand


def cylinder_braid(selected, twists):
    """Collect selected wires under the others, twist those wires and undo."""
    order = list(range(len(selected)))
    shuffle = []
    number_selected = 0
    for wire, chosen in enumerate(selected):
        if not chosen:
            continue
        position = order.index(wire)
        for index in range(position - 1, number_selected - 1, -1):
            shuffle.append((index, True))
            order[index:index + 2] = order[index:index + 2][::-1]
        number_selected += 1

    rotation = [(index, True) for index in range(number_selected - 1)] * number_selected
    if twists < 0:
        rotation = [(index, not over_left) for index, over_left in reversed(rotation)]
    undo = [(index, not over_left) for index, over_left in reversed(shuffle)]
    return shuffle + rotation * abs(twists) + undo


def twist_on_component(link, component, twists):
    entries = link.link_components[component]
    removed = {entry.crossing for entry in entries}
    assert len(removed) == len(entries), "twist component has self-crossings"
    remaining = {c: Crossing(c.label) for c in link.crossings if c not in removed}
    left = [Strand() for _ in entries]
    right = [Strand() for _ in entries]
    # With the unknot moving right, the interior is above and to its left.
    # Positions just before and after the twist strip, respectively.
    ports = {
        (entry.crossing, (entry.strand_index + offset) % 4): (strand, 0)
        for entry, before, after in zip(entries, right, left)
        for offset, strand in ((1, before), (3, after))
    }
    ports.update(
        {(old, port): (new, port) for old, new in remaining.items() for port in range(4)}
    )
    for (old, port), (new, slot) in ports.items():
        other = old.adjacent[port]
        new[slot] = ports[other]

    selected = [bool(entry.strand_index % 2) for entry in entries]
    endpoints = [strand[1] for strand in right]
    added = []
    for position, over_left in cylinder_braid(selected, twists):
        crossing = Crossing(len(link.crossings) + len(added))
        added.append(crossing)
        bottom_left, bottom_right, top_left, top_right = (
            (3, 0, 2, 1) if over_left else (0, 1, 3, 2)
        )
        crossing[bottom_left] = endpoints[position]
        crossing[bottom_right] = endpoints[position + 1]
        endpoints[position] = crossing[top_left]
        endpoints[position + 1] = crossing[top_right]
    for after, endpoint in zip(left, endpoints):
        after[1] = endpoint
    return snappy.Link(list(remaining.values()) + added + left + right)


def marked_match(exterior, reference):
    try:
        isometries = exterior.is_isometric_to(reference, return_isometries=True)
    except RuntimeError:
        return None
    return any(isometry.extends_to_link() for isometry in isometries)


def unknot_component(link):
    index, = [
        index for index, entries in enumerate(link.link_components)
        if len({entry.crossing for entry in entries}) == len(entries)
    ]
    return index


def alexander(link):
    return str(regina.Link.fromPD(link.PD_code(min_strand_index=1)).alexander())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--framing", nargs="+", type=int, default=[0, 1, -1])
    parser.add_argument("--all-y", action="store_true")
    parser.add_argument("--floer", action="store_true")
    args = parser.parse_args()
    for row in map(json.loads, Path(__file__).parent.parent.joinpath("covering-results.jsonl").open()):
        signature = row["sig"]
        if row["obstructed"] or not signature.startswith("y"):
            continue
        link = snappy.Link(regina.Link.fromSig(signature).pdData())
        assert len(link.link_components) == 2 and link.linking_number() == 0
        unknot = unknot_component(link)
        for turns in args.framing:
            knot = twist_on_component(link, unknot, turns)
            assert len(knot.link_components) == 1
            raw_pd = knot.PD_code()
            knot.simplify("global")
            ext = knot.exterior()
            checks = {}
            for slope in (sorted({turns, -turns})):
                x = link.exterior()
                x.dehn_fill((1, slope), unknot)
                filled = x.filled_triangulation([unknot])
                checks[slope] = {
                    "marked_match": marked_match(ext, filled),
                    "volume_difference": abs(float(ext.volume()) - float(filled.volume())),
                }
            result = dict(
                sig=signature, turns=turns, raw_pd=raw_pd, pd=knot.PD_code(),
                crossings=len(knot.crossings), fill_checks=checks, alexander=alexander(knot),
            )
            print(json.dumps(result), flush=True)
            if args.floer:
                fk = knot.knot_floer_homology()
                print(json.dumps(dict(sig=signature, turns=turns, tau=fk["tau"],
                                      epsilon=fk["epsilon"], seifert_genus=fk["seifert_genus"])),
                      flush=True)
        if not args.all_y:
            break


if __name__ == "__main__":
    main()
