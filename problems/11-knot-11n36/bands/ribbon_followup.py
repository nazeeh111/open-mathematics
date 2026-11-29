"""Try a second oriented ribbon band when the first splits off an unknot."""

import argparse
import json
from pathlib import Path
import random

import regina
import snappy

from ribbon import ribbon_search
from search import alexander_data, fox_milnor_possible


def diagram_key(link):
    return regina.Link.fromPD(link.PD_code(min_strand_index=1)).sig(allowReflection=False)


def same_marked_exterior(first, second):
    try:
        return any(item.extends_to_link()
                   for item in first.is_isometric_to(second, return_isometries=True))
    except (ValueError, RuntimeError):
        return False


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("first_search", type=Path)
    parser.add_argument("--max-core", type=int, default=0)
    parser.add_argument("--max-twists", type=int, default=5)
    args = parser.parse_args()
    random.seed(20261129)
    rows = [json.loads(line) for line in args.first_search.read_text().splitlines()]
    assert "counts" in rows[-1], "first search not complete"
    original = snappy.Link(rows[0]["pd"])
    reference = original.exterior()
    original_key = diagram_key(original)
    already_seen = {original_key}
    representatives = [reference]
    trials = 0
    candidates = 0
    for record in rows[1:-1]:
        if not record.get("remaining_knot"):
            continue
        remaining = snappy.Link(record["simplified_pd"])
        key = diagram_key(remaining)
        if key in already_seen:
            continue
        already_seen.add(key)
        if not fox_milnor_possible(alexander_data(remaining)):
            continue
        exterior = remaining.exterior()
        if any(abs(float(other.volume() - exterior.volume())) < 1e-6
               and same_marked_exterior(exterior, other) for other in representatives):
            continue
        representatives.append(exterior)
        candidates += 1
        for result in ribbon_search(remaining, args.max_core, args.max_twists):
            if "counts" in result:
                trials += result["counts"].get("oriented_bands", 0)
            elif result.get("unlink") or result.get("ribbon_cache"):
                print(json.dumps({"first_band": record, "second_band": result}), flush=True)
    print(json.dumps({"distinct_remaining_knot_candidates": candidates,
                      "oriented_bands": trials, "first_search": args.first_search.name,
                      "max_core": args.max_core, "max_twists": args.max_twists}), flush=True)


if __name__ == "__main__":
    main()
