"""Search oriented splits of one-component targets for ribbon reductions."""

import argparse
from collections import Counter
import json
from pathlib import Path
import random
import sqlite3

import regina
import snappy
from spherogram.links.bands.core import (
    Band, add_one_band, normalize_crossing_labels,
)

from resume import ExactCache, SCHEMA
from search import band_paths


def oriented_bands(link, max_core, max_twists):
    for path in band_paths(link, max_core):
        if path[-1].strand_label() in {strand.strand_label() for strand in path[1:-1]}:
            continue
        core = len(path) - 2
        coordinates = [(strand.crossing.label, strand.strand_index) for strand in path]
        first, last = path[0], path[-1]
        parity = int((first == first.oriented()) == (last == last.oriented()))
        for twist in range(-max_twists, max_twists + 1):
            if twist % 2 == parity:
                for mask in range(2**core):
                    yield Band(coordinates, mask, twist)


def regina_link(link):
    return regina.Link.fromPD(link.PD_code(min_strand_index=1))


def ribbon_search(link, max_core, max_twists, cache=None):
    stats = Counter()
    normalize_crossing_labels(link)
    for band in oriented_bands(link, max_core, max_twists):
        stats["oriented_bands"] += 1
        output = add_one_band(link, band)
        assert len(output.link_components) == 2
        if any(map(any, output.linking_matrix())):
            continue
        stats["linking_zero"] += 1
        after_band = output.PD_code()
        output.simplify("level", type_III_limit=50)
        if not output.crossings:
            yield {"band": band.compressed_spec(), "banded_pd": after_band, "unlink": True}
            continue
        exact_diagram = regina_link(output)
        exact_diagram.simplify()
        if not exact_diagram.size():
            yield {"band": band.compressed_spec(), "banded_pd": after_band, "unlink": True}
            continue
        result = {
            "band": band.compressed_spec(), "banded_pd": after_band,
            "simplified_pd": output.PD_code(),
        }
        if len(output.link_components) == 1:
            # The other component was eliminated by explicit Reidemeister moves.
            output.unlinked_unknot_components = 0
            hfk = cache.hfk(output) if cache else output.knot_floer_homology()
            if hfk["tau"] or hfk["epsilon"]:
                continue
            result["remaining_knot"] = True
        exterior = output.exterior()
        if exterior.solution_type(enum=True) not in {1, 2}:
            if exterior.fundamental_group().num_relators() == 0:
                result["free_group_presentation"] = True
        else:
            if cache:
                match = cache.ribbon(exterior)
            else:
                manifold = snappy.RibbonLinks.identify(exterior, extends_to_link=True)
                match = manifold.name() if manifold else None
            if match:
                result["ribbon_cache"] = match
        if len(result) > 3:
            yield result
    yield {"counts": dict(stats), "cache": dict(cache.stats)} if cache else {"counts": dict(stats)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", help="SnapPy knot name or JSON file with one PD array")
    parser.add_argument("--max-core", type=int, default=3)
    parser.add_argument("--max-twists", type=int, default=5)
    parser.add_argument("--exact-cache", action="store_true")
    args = parser.parse_args()
    random.seed(20261129)
    if Path(args.input).is_file():
        link = snappy.Link(json.loads(Path(args.input).read_text()))
    else:
        link = snappy.Link(args.input)
    print(json.dumps({"settings": vars(args), "pd": link.PD_code()}), flush=True)
    with sqlite3.connect(":memory:") as db:
        cache = None
        if args.exact_cache:
            db.executescript(SCHEMA)
            cache = ExactCache(db)
        for result in ribbon_search(link, args.max_core, args.max_twists, cache=cache):
            print(json.dumps(result), flush=True)


if __name__ == "__main__":
    main()
