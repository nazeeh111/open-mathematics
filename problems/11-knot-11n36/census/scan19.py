"""Screen exact unmatched diagrams against 19-crossing Dunfield–Gong statuses."""

import argparse
from bisect import bisect_left, bisect_right
import bz2
from collections import defaultdict
import csv
import json
from pathlib import Path

import snappy

from check import STATUS_FIELDS, VOLUME_TOLERANCE, emit, marked_isometry


def status_shortlist(path, targets, include_nonslice):
    by_det = defaultdict(list)
    for row in targets:
        by_det[row["determinant"]].append(row)
    for group in by_det.values():
        group.sort(key=lambda row: row["volume"])
    volumes = {det: [row["volume"] for row in group] for det, group in by_det.items()}
    shortlisted = {}
    counts = defaultdict(int)
    with bz2.open(path, "rt", newline="") as f:
        fields = next(csv.reader([f.readline()]))
        assert fields[:11] == [
            "name", "num_cross", "alt", "volume", "det", "alex",
            "genus3", "fibered", "slice", "ribbon", "top_slice",
        ]
        for line in f:
            # The first five fields do not contain quoted commas.
            name, crossings, _, volume, determinant, _ = line.split(",", 5)
            if crossings != "19":
                continue
            det = int(determinant)
            if det not in volumes:
                continue
            vol = float(volume)
            start = bisect_left(volumes[det], vol - VOLUME_TOLERANCE)
            stop = bisect_right(volumes[det], vol + VOLUME_TOLERANCE)
            if start == stop:
                continue
            row = dict(zip(fields, next(csv.reader([line]))))
            assert row["name"] == name
            counts[row["slice"]] += 1
            if include_nonslice or row["slice"] != "-1":
                shortlisted[name] = (row, by_det[det][start:stop])
    return shortlisted, counts


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("targets", type=Path)
    parser.add_argument("statuses", type=Path)
    parser.add_argument("geometries", type=Path)
    parser.add_argument("--include-nonslice", action="store_true")
    args = parser.parse_args()
    targets = [json.loads(line) for line in args.targets.read_text().splitlines()]
    shortlisted, counts = status_shortlist(args.statuses, targets, args.include_nonslice)
    emit({
        "targets": len(targets),
        "status_rows_within_volume_tolerance_by_sliceness": dict(counts),
        "shortlisted_names": sorted(shortlisted),
    })
    pairs = matches = 0
    failures = []
    if shortlisted:
        with bz2.open(args.geometries, "rt", newline="") as f:
            fields = next(csv.reader([f.readline()]))
            for line in f:
                _, name, _ = line.split(",", 2)
                if name not in shortlisted:
                    continue
                geometry = dict(zip(fields, next(csv.reader([line]))))
                status, similar = shortlisted.pop(name)
                reference = snappy.Manifold(geometry["triangulation"])
                for candidate in similar:
                    pairs += 1
                    exterior = snappy.Link(candidate["simplified_pd"]).exterior()
                    peripheral, failed = marked_isometry(exterior, reference)
                    if failed:
                        failures.append([name, candidate["diagram_signature"]])
                    if peripheral is not None:
                        matches += 1
                        error = abs(exterior.high_precision().volume() - reference.high_precision().volume())
                        emit({
                            **candidate, "name": name, "census_triangulation": geometry["triangulation"],
                            "status": {key: status[key] for key in STATUS_FIELDS if status[key]},
                            "peripheral_map": peripheral, "high_precision_volume_error": str(error),
                        })
                if not shortlisted:
                    break
    emit({
        "tested_pairs": pairs, "matches": matches, "isometry_failures": failures,
        "geometry_missing": sorted(shortlisted),
    })


if __name__ == "__main__":
    main()
