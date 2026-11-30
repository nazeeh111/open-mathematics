"""Try all framings on bounded same-component band cores of KT–unknot links."""

import argparse
from collections import Counter
import json
from pathlib import Path
import random
import sys

import regina
import snappy
from spherogram.links.bands.core import Band, add_one_band, normalize_crossing_labels
from spherogram.links.simplify import random_reverse_move

HERE = Path(__file__).resolve().parent
sys.path.extend([str(HERE.parent), str(HERE.parents[1] / "bands")])
from search import band_paths, repeated_face_paths
from second_framings import component, linking_entries
from split_links import nullity


def as_regina(link):
    if not link.crossings:
        return regina.Link(link.unlinked_unknot_components)
    return regina.Link.fromPD(link.PD_code(min_strand_index=1))


def from_signature(signature):
    diagram = regina.Link.fromSig(signature)
    assert diagram.countTrivialComponents() == 0
    return snappy.Link([[value - 1 for value in crossing] for crossing in diagram.pdData()])


def families(link, max_core, min_core=0, max_own_core=None, repeated_faces=False):
    normalize_crossing_labels(link)
    paths = repeated_face_paths if repeated_faces else band_paths
    for path in paths(link, max_core):
        first, last = path[0], path[-1]
        cut = component(first)
        if cut != component(last):
            continue
        interior = path[1:-1]
        if len(interior) < min_core:
            continue
        if max_own_core is not None and sum(component(s) == cut for s in interior) > max_own_core:
            continue
        if last.strand_label() in {strand.strand_label() for strand in interior}:
            continue
        coords = [(strand.crossing.label, strand.strand_index) for strand in path]
        parity = int((first == first.oriented()) == (last == last.oriented()))
        mark = link.link_components[1 - cut][0]
        for mask in range(2 ** len(interior)):
            yield cut, mark, coords, mask, parity


def zero_linking(link, mark, coords, mask, parity):
    def make(full_twists):
        twist = parity + 2 * full_twists
        result = add_one_band(link, Band(coords, mask, twist))
        assert len(result.link_components) + result.unlinked_unknot_components == 3
        other = result.crossings[mark.crossing.label].strand_components[mark.strand_index]
        linking = linking_entries(result)
        if any(value for pair, value in linking.items() if other in pair):
            return result, None
        new_pair = tuple(index for index in range(3) if index != other)
        return result, abs(linking.get(new_pair, 0))

    zero, a = make(0)
    if a is None:
        return None
    if a == 0:
        return parity, zero
    one, b = make(1)
    assert b is not None
    offset, = (value for value in (a, -a) if abs(value + 1) == b)
    n = -offset
    result = one if n == 1 else make(n)[0]
    assert not any(linking_entries(result).values())
    return parity + 2 * n, result


def expected_jones():
    unlink = regina.Link(2).jones()
    known = {"three_unlink": regina.Link(3).jones()}
    kt = snappy.Link("K11n42")
    for name, link in (("KT_plus_two_unlinks", kt), ("mirror_KT_plus_two_unlinks", kt.mirror())):
        known[name] = as_regina(link).jones() * unlink * unlink
    return unlink, known


def search(link, label, args):
    search_options = {
        "max_core": args.max_core, "min_core": args.min_core,
        "max_own_core": args.max_own_core, "repeated_faces": args.repeated_faces,
    }
    unlink, expected = expected_jones()
    counts = Counter()
    print(json.dumps({"label": label, "pd": link.PD_code(), **search_options,
                      "component_crossings": [len(link.sublink(i).crossings) for i in range(2)]}), flush=True)
    for cut, mark, coords, mask, parity in families(link, **search_options):
        core = len(coords) - 2
        counts[f"core_{core}"] += 1
        counts[f"cut_{cut}"] += 1
        found = zero_linking(link, mark, coords, mask, parity)
        if found is None:
            continue
        twist, banded = found
        counts["pairwise_zero"] += 1
        if nullity(banded, (2, 3, 5), 101) < 2 or nullity(banded, (5, 7, 11), 103) < 2:
            continue
        counts["fox_rank_survivors"] += 1
        reduced = as_regina(banded)
        lost = banded.unlinked_unknot_components if banded.crossings else 0
        polynomial = reduced.jones()
        for _ in range(lost):
            polynomial *= unlink
        avenue = [name for name, value in expected.items() if polynomial == value]
        if not avenue:
            continue
        counts["jones_candidates"] += 1
        reduced.simplify()
        while reduced.size() and reduced.simplifyExhaustive(0, 1):
            pass
        circles = lost + reduced.countTrivialComponents()
        report = {
            "label": label, "cut": cut, "coords": coords, "mask": mask, "twist": twist,
            "banded_pd": banded.PD_code(), "matching_jones": avenue, "pd_after": reduced.pdData(),
            "crossings_after": reduced.size(), "trivial_components": circles,
            "diagram_components": reduced.countDiagramComponents(),
        }
        if not reduced.size() and circles == 3:
            report["certificate"] = "three_unlink"
        if reduced.size() and circles == 2 and reduced.countComponents() == reduced.countTrivialComponents() + 1:
            knot = snappy.Link(reduced.pdData())
            if knot.exterior().solution_type(enum=True) in (1, 2):
                names = [m.name() for m in knot.exterior().identify(extends_to_link=True)]
                report["remaining_knot_identification"] = names
                if "K11n42" in names:
                    report["candidate"] = "split_KT_plus_two_unknots"
        print(json.dumps(report), flush=True)
    print(json.dumps({"label": label, "counts": counts}), flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mode", choices=("controls", "shortest", "all", "variants"), required=True)
    parser.add_argument("--max-core", type=int, default=2)
    parser.add_argument("--min-core", type=int, default=0)
    parser.add_argument("--max-own-core", type=int)
    parser.add_argument("--repeated-faces", action="store_true")
    parser.add_argument("--variant-count", type=int, default=6)
    parser.add_argument("--start", type=int, default=0)
    parser.add_argument("--stop", type=int)
    parser.add_argument("--skip-completed", type=Path)
    args = parser.parse_args()
    random.seed(11036)
    if args.mode == "controls":
        for knot in ("K6a3", "K11n42"):
            pd = snappy.Link(knot).PD_code()
            label = 2 * len(pd)
            source = snappy.Link(pd + [(label, label + 1, label + 1, label)])
            assert len(source.link_components) == 2
            search(source, knot + "-split-unknot", args)
        return
    records = [json.loads(line) for line in (HERE / "targets.jsonl").read_text().splitlines()]
    fixtures = [(r["sig"], from_signature(r["sig"])) for r in records]
    fixtures.sort(key=lambda row: (len(row[1].crossings), row[0]))
    if args.mode == "all":
        if args.skip_completed:
            done = {r["label"] for r in map(json.loads, args.skip_completed.read_text().splitlines())
                    if "counts" in r}
            fixtures = [(label, source) for label, source in fixtures if label not in done]
        for label, source in fixtures[args.start:args.stop]:
            search(source, label, args)
    elif args.mode == "shortest":
        search(fixtures[0][1], fixtures[0][0], args)
    else:
        signature, first = fixtures[0]
        variants = []
        for index in range(args.variant_count):
            source = first.copy()
            for move in (2, 1):
                random_reverse_move(source, move, len(source.crossings))
            source._rebuild()
            variants.append((f"{signature}-expanded-{index}", source))
        for label, source in variants:
            search(source, label, args)


if __name__ == "__main__":
    main()
