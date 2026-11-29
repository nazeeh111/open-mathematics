"""Match each distinct survivor diagram to Dunfield–Gong by meridional isometry."""

import argparse
from bisect import bisect_left, bisect_right
import bz2
from collections import Counter, defaultdict
import csv
import hashlib
import json
from pathlib import Path

import regina
import snappy


VOLUME_TOLERANCE = 1e-5
STATUS_FIELDS = (
    "num_cross", "slice", "ribbon", "top_slice", "ribbon_bound", "ribbon_to",
    "ribbon_cert", "concord_to", "HKL_basic", "HKL_fancy", "HKL_direct",
    "HKL_ribbon_obs", "s_0", "tau", "epsilon",
)


def emit(data):
    print(json.dumps(data, separators=(",", ":")), flush=True)


def read_snapshot(path, checksum):
    data = path.read_bytes()
    if checksum is None or hashlib.sha256(data).hexdigest() == checksum:
        return data
    digest = hashlib.sha256()
    length = 0
    for line in data.splitlines(keepends=True):
        length += len(line)
        digest.update(line)
        if digest.hexdigest() == checksum:
            return data[:length]
    raise ValueError(f"No prefix of {path} matches the pinned digest")


def read_candidates(paths, checksums=None):
    candidates = {}
    for path in paths:
        data = read_snapshot(path, checksums[path.name] if checksums is not None else None)
        counts = Counter()
        diagrams = {}
        for lineno, line in enumerate(data.splitlines(), start=1):
            try:
                row = json.loads(line)
            except json.JSONDecodeError:
                continue
            if "input_pd" in row:
                diagrams[row["diagram"]] = row["input_pd"]
            if row.get("tau") != 0 or row.get("epsilon") != 0:
                continue
            pd = row["simplified_pd"]
            counts["survivors"] += 1
            signature = regina.Link.fromPD(
                [[arc + 1 for arc in crossing] for crossing in pd]
            ).sig()
            if signature not in candidates:
                counts["new_diagrams"] += 1
                candidates[signature] = dict(
                    source=path.name, line=lineno, diagram_signature=signature,
                    input_pd=diagrams[row["diagram"]], **row,
                )
        emit({"log": path.name, "sha256": hashlib.sha256(data).hexdigest(), **counts})
    by_det = defaultdict(list)
    for candidate in candidates.values():
        exterior = snappy.Link(candidate["simplified_pd"]).exterior()
        candidate["exterior"] = exterior
        candidate["volume"] = float(exterior.volume())
        if exterior.solution_type(enum=True) in (1, 2):
            by_det[candidate["determinant"]].append(candidate)
    for group in by_det.values():
        group.sort(key=lambda row: row["volume"])
    return candidates, by_det


def read_statuses(path, by_det):
    volumes = {det: [candidate["volume"] for candidate in group] for det, group in by_det.items()}
    statuses = {}
    with bz2.open(path, "rt", newline="") as f:
        for row in csv.DictReader(f):
            det = int(row["det"])
            if det not in volumes or int(row["num_cross"]) > 18:
                continue
            vol = float(row["volume"])
            start = bisect_left(volumes[det], vol - VOLUME_TOLERANCE)
            end = bisect_right(volumes[det], vol + VOLUME_TOLERANCE)
            if start != end:
                statuses[row["name"]] = (row, by_det[det][start:end])
    return statuses


def marked_isometry(exterior, reference):
    try:
        isometries = exterior.is_isometric_to(reference, return_isometries=True)
    except RuntimeError:
        return None, True
    for isometry in isometries:
        if isometry.extends_to_link():
            return [[int(value) for value in row] for row in isometry.cusp_maps()[0]], False
    return None, False


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("statuses", type=Path)
    parser.add_argument("geometries", type=Path)
    parser.add_argument("logs", type=Path, nargs="+")
    parser.add_argument("--through-summary", type=Path)
    args = parser.parse_args()
    checksums = None
    if args.through_summary:
        summary = json.loads(args.through_summary.read_text())
        checksums = {row["log"]: row["sha256"] for row in summary["logs"]}
    candidates, by_det = read_candidates(args.logs, checksums)
    statuses = read_statuses(args.statuses, by_det)
    matches, failures, pairs = [], [], 0
    with bz2.open(args.geometries, "rt", newline="") as f:
        for row in csv.DictReader(f):
            if row["name"] not in statuses:
                continue
            status, similar = statuses.pop(row["name"])
            reference = snappy.Manifold(row["triangulation"])
            for candidate in similar:
                pairs += 1
                exterior = candidate["exterior"]
                peripheral, failed = marked_isometry(exterior, reference)
                if failed:
                    failures.append([row["name"], candidate["diagram_signature"]])
                if peripheral is None:
                    continue
                high_precision_error = abs(exterior.high_precision().volume() - reference.high_precision().volume())
                result = {key: value for key, value in candidate.items() if key != "exterior"}
                result.update({
                    "name": row["name"], "census_triangulation": row["triangulation"],
                    "candidate_triangulation": exterior.triangulation_isosig(),
                    "status": {key: status[key] for key in STATUS_FIELDS if status[key]},
                    "peripheral_map": peripheral,
                    "high_precision_volume_error": str(high_precision_error),
                })
                matches.append(result)
                emit(result)
            if not statuses:
                break
    emit({
        "total_unique_diagrams": len(candidates),
        "hyperbolic_numerical_screen": sum(map(len, by_det.values())),
        "tested_pairs": pairs,
        "matched_diagrams": len({r["diagram_signature"] for r in matches}),
        "matched_knots": sorted({r["name"] for r in matches}),
        "isometry_failures": failures,
        "geometry_missing": sorted(statuses),
    })


if __name__ == "__main__":
    main()
