"""Look for 11n36 by band surgery starting from KnotInfo slice knots."""

import argparse
import csv
from itertools import product
import json
from pathlib import Path
import random

import snappy
from spherogram.links.bands.core import Band, add_one_band, normalize_crossing_labels

from search import alexander_data, band_paths, goeritz


def reverse_bands(link, max_core, max_twists):
    for path in band_paths(link, max_core):
        if path[-1].strand_label() in {strand.strand_label() for strand in path[1:-1]}:
            continue
        core = len(path) - 2
        first, last = path[0], path[-1]
        parity = int((first == first.oriented()) != (last == last.oriented()))
        coordinates = [(strand.crossing.label, strand.strand_index) for strand in path]
        for twist in range(-max_twists, max_twists + 1):
            if twist % 2 == parity:
                for over in product((False, True), repeat=core):
                    yield Band(coordinates, over, twist)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-core", type=int, default=1)
    parser.add_argument("--max-twists", type=int, default=3)
    parser.add_argument("--min-crossing", type=int, default=1)
    parser.add_argument("--max-crossing", type=int, default=12)
    parser.add_argument("--shard", type=int, default=0)
    parser.add_argument("--shards", type=int, default=1)
    args = parser.parse_args()
    print(json.dumps({"settings": vars(args), "snappy": snappy.__version__}), flush=True)
    random.seed(20261129)
    target = snappy.Link("K11n36")
    target_alexander = alexander_data(target)
    expected_det = abs(sum((-1)**i * a for i, a in enumerate(target_alexander)))
    target_exterior = target.exterior()
    with Path(__file__).with_name("slice-inputs.csv").open() as inputs:
        rows = [r for r in csv.DictReader(inputs)
                if args.min_crossing <= int(r["crossing_number"]) <= args.max_crossing]
    for row in rows[args.shard::args.shards]:
        knot = row["name"]
        link = snappy.Link(knot)
        normalize_crossing_labels(link)
        tested = matches = 0
        for band in reverse_bands(link, args.max_core, args.max_twists):
            output = add_one_band(link, band)
            assert len(output.link_components) == 1
            tested += 1
            goeritz_matrix, _ = goeritz(output)
            if abs(int(goeritz_matrix.matdet())) != expected_det:
                continue
            if alexander_data(output) not in (target_alexander, [-a for a in target_alexander]):
                continue
            matches += 1
            after_band = output.PD_code()
            output.simplify("level", type_III_limit=50)
            exterior = output.exterior()
            names = [M.name() for M in exterior.identify(extends_to_link=True)]
            is_target = "K11n36" in names
            if not is_target and exterior.solution_type(enum=True) in {1, 2}:
                try:
                    isometries = exterior.is_isometric_to(target_exterior, return_isometries=True)
                    is_target = any(isom.extends_to_link() for isom in isometries)
                except RuntimeError:
                    pass
            print(json.dumps({
                "source": knot, "source_pd": link.PD_code(),
                "band": band.compressed_spec(), "banded_pd": after_band,
                "simplified_pd": output.PD_code(), "identified": names,
                "target_geometric_match": is_target,
            }), flush=True)
        print(json.dumps({"source": knot, "tested": tested, "alexander_matches": matches}), flush=True)


if __name__ == "__main__":
    main()
