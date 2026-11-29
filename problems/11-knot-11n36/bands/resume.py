"""Resume a frozen wide band search with transactional checkpoints."""

import argparse
from collections import Counter
from dataclasses import dataclass
import hashlib
from importlib.metadata import version
import json
from math import isqrt
from pathlib import Path
import random
import sqlite3
import time
from types import SimpleNamespace

import regina
import snappy
from spherogram.links.bands.core import Band, add_one_band, normalize_crossing_labels

from search import evaluate_band, goeritz, trial_specs


SCHEMA = """
CREATE TABLE IF NOT EXISTS metadata (
    key TEXT PRIMARY KEY,
    value TEXT NOT NULL
);
CREATE TABLE IF NOT EXISTS jobs (
    label TEXT PRIMARY KEY,
    next INTEGER NOT NULL,
    total INTEGER NOT NULL
);
CREATE TABLE IF NOT EXISTS survivors (
    label TEXT,
    ordinal INTEGER,
    payload TEXT NOT NULL,
    PRIMARY KEY (label, ordinal)
);
CREATE TABLE IF NOT EXISTS cache (
    kind TEXT,
    key TEXT,
    value TEXT NOT NULL,
    PRIMARY KEY (kind, key)
);
"""


def bind_archive(db, directory):
    files = ("atlas-wide.jsonl", "variation-wide.jsonl", "variants-algebra.jsonl")
    archive = {name: hashlib.sha256((directory / name).read_bytes()).hexdigest() for name in files}
    archive["versions"] = {package: version(package) for package in
                           ("snappy", "spherogram", "regina", "cypari")}
    record = json.dumps(archive, sort_keys=True)
    with db:
        db.execute("INSERT OR IGNORE INTO metadata VALUES ('archive', ?)", (record,))
        saved, = db.execute("SELECT value FROM metadata WHERE key='archive'").fetchone()
        if saved != record:
            raise ValueError("database archive hashes or dependency versions differ")


def read_rows(path):
    with path.open() as stream:
        return list(map(json.loads, stream))


def spec_key(spec):
    coordinates, over, twist = spec
    return tuple(map(tuple, coordinates)), tuple(over), twist


@dataclass
class Job:
    label: str
    index: int
    link: object
    settings: SimpleNamespace
    specs: list
    legacy_prefix: int
    already_tested: frozenset


def load_jobs(directory, family):
    legacy = read_rows(directory / f"{family}.jsonl")
    settings = SimpleNamespace(**(legacy[0] | {"algebra_only": False, "repeated_faces": False}))
    source = legacy if family == "atlas-wide" else read_rows(directory / "variants-algebra.jsonl")
    inputs = {r["diagram"]: r["input_pd"] for r in source if "input_pd" in r}
    legacy_inputs = {r["diagram"]: r["input_pd"] for r in legacy if "input_pd" in r}
    assert all(inputs[index] == pd for index, pd in legacy_inputs.items())
    complete = {r["diagram"] for r in legacy if "counts" in r}
    for index, pd in sorted(inputs.items()):
        link = snappy.Link(pd)
        assert [list(crossing) for crossing in link.PD_code()] == pd
        normalize_crossing_labels(link)
        specs = [spec for _, spec in trial_specs(link, settings)]
        if index in complete:
            prefix = len(specs)
            summary = next(row["counts"] for row in legacy if row.get("diagram") == index and "counts" in row)
            assert prefix == sum(row["bands"] for row in summary.values())
        else:
            positions = {spec_key(spec): i for i, spec in enumerate(specs, start=1)}
            assert len(positions) == len(specs)
            visited = [positions[spec_key((r["band"], r["strand_under_band"], r["half_twists"]))]
                       for r in legacy if r.get("diagram") == index and "band" in r]
            assert visited == sorted(set(visited))
            prefix = visited[-1] if visited else 0
        already_tested = frozenset()
        if family == "atlas-wide":
            baseline = read_rows(directory / "variation-wide.jsonl")
            atlas = next(r for r in baseline if r.get("diagram") == 0 and "input_pd" in r)
            counts = next(r["counts"] for r in baseline if r.get("diagram") == 0 and "counts" in r)
            assert atlas["input_pd"] == pd
            already_tested = frozenset(
                ordinal for ordinal, (_, over, twist) in enumerate(specs)
                if len(over) <= baseline[0]["max_core"] and abs(twist) <= baseline[0]["max_twists"]
            )
            assert len(already_tested) == sum(row["bands"] for row in counts.values())
        yield Job(f"{family}/{index}", index, link, settings, specs, prefix, already_tested)


class ExactCache:
    def __init__(self, database):
        self.database = database
        self.stats = Counter()

    def lookup(self, kind, key, evaluate):
        row = self.database.execute("SELECT value FROM cache WHERE kind=? AND key=?", (kind, key)).fetchone()
        if row is not None:
            self.stats[f"{kind}_hit"] += 1
            return json.loads(row[0])
        value = evaluate()
        self.database.execute("INSERT INTO cache VALUES (?, ?, ?)", (kind, key, json.dumps(value)))
        self.stats[f"{kind}_miss"] += 1
        return value

    def hfk(self, diagram):
        pd = diagram.PD_code(min_strand_index=1)
        key = regina.Link.fromPD(pd).sig(allowReflection=False)

        def compute():
            result = diagram.knot_floer_homology()
            return {key: result[key] for key in ("tau", "epsilon", "nu", "seifert_genus")}

        return self.lookup("hfk", key, compute)

    def ribbon(self, exterior):
        # The decorated signature retains the peripheral curves and
        # orientation. Equality is an exact marked combinatorial match.
        def key(triangulation):
            return triangulation.triangulation_isosig(decorated=True, ignore_orientation=False)

        def lookup_canonical():
            try:
                triangulation = exterior.canonical_retriangulation()
            except (RuntimeError, ValueError):
                triangulation = exterior
            return self.lookup("ribbon", key(triangulation), identify)

        def identify():
            match = snappy.RibbonLinks.identify(exterior, extends_to_link=True)
            return match.name() if match else None

        return self.lookup("ribbon_raw", key(exterior), lookup_canonical)


class TwistDeterminants:
    """Compute the determinant in each framing-parity family from two probes."""

    def __init__(self, link, determinant_cap):
        self.link = link
        matrix, _ = goeritz(link)
        self.step = 2 * abs(int(matrix.matdet()))
        self.families = {}
        self.cap = determinant_cap
        self.cap_residues = {
            sign * square**2 % self.step
            for square in range(1, isqrt(determinant_cap or 0) + 1, 2)
            for sign in (-1, 1)
        }

    def direct(self, coordinates, over, twist):
        diagram = add_one_band(self.link, Band(coordinates, over, twist))
        matrix, _ = goeritz(diagram)
        return abs(int(matrix.matdet()))

    def __call__(self, spec):
        coordinates, over, twist = spec
        parity = twist % 2
        key = tuple(coordinates), over, parity
        if key not in self.families:
            a = self.direct(coordinates, over, parity)
            if self.cap is not None and a % self.step not in self.cap_residues:
                # The absolute determinant is congruent to a or -a
                # modulo the full-twist step everywhere in this family.
                self.families[key] = (self.cap + 1, 0)
            else:
                second = self.direct(coordinates, over, parity - 2)
                choices = [step for step in (self.step, -self.step) if abs(a - step) == second]
                self.families[key] = (a, choices[0]) if len(choices) == 1 else None
        values = self.families[key]
        if values is None:
            return self.direct(*spec)
        a, step = values
        return abs(a + step * ((twist - parity) // 2))


def seed_cache(db, path):
    with db, path.open() as source:
        for line in source:
            row = json.loads(line)
            value = row["value"]
            db.execute(
                """INSERT INTO cache VALUES (?, ?, ?)
                   ON CONFLICT (kind, key) DO UPDATE SET value=excluded.value
                   WHERE cache.value='null'""",
                (row["kind"], row["key"], json.dumps(value)),
            )


def run_job(db, job, limit, cache, batch_size, determinant_cap, determinant_floor, first, last):
    initial = max(first or 0, job.legacy_prefix)
    final = min(last if last is not None else len(job.specs), len(job.specs))
    if initial > final:
        raise ValueError("ordinal range is outside the unfinished job")
    if first is not None or last is not None:
        job.label += f"/ordinals-{initial}-{final}"
    db.execute("INSERT OR IGNORE INTO jobs VALUES (?, ?, ?)", (job.label, initial, final))
    start, total = db.execute("SELECT next, total FROM jobs WHERE label=?", (job.label,)).fetchone()
    assert total == final and initial <= start <= total
    end = min(start + limit, total) if limit is not None else total
    started = time.monotonic()
    counts = Counter()
    seed_family = "/".join(job.label.split("/")[:2])
    determinants = TwistDeterminants(job.link, determinant_cap)
    for offset in range(start, end, batch_size):
        stop = min(offset + batch_size, end)
        with db:
            for ordinal in range(offset, stop):
                if ordinal in job.already_tested:
                    counts["already_tested"] += 1
                    continue
                spec = job.specs[ordinal]
                determinant = determinants(spec)
                within_cap = determinant_cap is None or determinant <= determinant_cap
                if isqrt(determinant)**2 != determinant or not within_cap or determinant < determinant_floor:
                    counts["determinant_excluded"] += 1
                    continue
                random.seed(f"{job.settings.seed}/{seed_family}/{ordinal}")
                result = evaluate_band(job.link, spec, job.settings, counts, job.index, cache)
                assert result is None or result["determinant"] == determinant
                if result is not None:
                    db.execute("INSERT INTO survivors VALUES (?, ?, ?)", (job.label, ordinal, json.dumps(result)))
                    if result.get("unknot_diagram") or result.get("ribbon_cache"):
                        print(json.dumps({"job": job.label, "ordinal": ordinal, "hit": result}), flush=True)
            db.execute("UPDATE jobs SET next=? WHERE label=?", (stop, job.label))
    return {"job": job.label, "start": start, "next": end, "total": total,
            "counts_this_call": counts, "cache": cache.stats,
            "seconds": round(time.monotonic() - started, 3)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("family", choices=["atlas-wide", "variation-wide"])
    parser.add_argument("--database", type=Path)
    parser.add_argument("--diagram", type=int)
    parser.add_argument("--limit", type=int)
    parser.add_argument("--batch", type=int, default=256)
    parser.add_argument("--plan", action="store_true")
    parser.add_argument("--determinant-cap", type=int)
    parser.add_argument("--determinant-floor", type=int, default=1)
    parser.add_argument("--seed-cache", type=Path, action="append", default=[])
    parser.add_argument("--start", type=int, help="inclusive zero-based ordinal")
    parser.add_argument("--stop", type=int, help="exclusive zero-based ordinal")
    output_mode = parser.add_mutually_exclusive_group()
    output_mode.add_argument("--status", action="store_true")
    output_mode.add_argument("--export", action="store_true")
    output_mode.add_argument("--cache-export", action="store_true")
    args = parser.parse_args()
    if not args.plan and args.database is None:
        parser.error("--database is required for execution")
    if any(value is not None and value < 1 for value in (args.batch, args.limit, args.determinant_cap, args.determinant_floor)):
        parser.error("batch, limit, and determinant cap must be positive")
    if args.determinant_cap is not None and args.determinant_floor > args.determinant_cap:
        parser.error("determinant floor cannot exceed the cap")
    if any(value is not None and value < 0 for value in (args.start, args.stop)):
        parser.error("ordinal bounds must be nonnegative")
    directory = Path(__file__).resolve().parent
    jobs = load_jobs(directory, args.family)
    if args.diagram is not None:
        jobs = (job for job in jobs if job.index == args.diagram)
    if args.plan:
        for job in jobs:
            print(json.dumps({"job": job.label, "legacy_prefix": job.legacy_prefix,
                              "total": len(job.specs),
                              "reused_after_prefix": sum(i >= job.legacy_prefix for i in job.already_tested),
                              "remaining": len(job.specs) - job.legacy_prefix
                              - sum(i >= job.legacy_prefix for i in job.already_tested)}))
        return
    with sqlite3.connect(args.database, timeout=60) as db:
        db.executescript(SCHEMA)
        bind_archive(db, directory)
        for path in args.seed_cache:
            seed_cache(db, path)
        if args.cache_export:
            for kind, key, value in db.execute("SELECT kind, key, value FROM cache ORDER BY kind, key"):
                print(json.dumps({"kind": kind, "key": key, "value": json.loads(value)}))
            return
        if args.status or args.export:
            # Read the cursor and its survivors from one database snapshot.
            db.execute("BEGIN")
            for label, cursor, total in db.execute("SELECT label, next, total FROM jobs ORDER BY label"):
                if not label.startswith(f"{args.family}/"):
                    continue
                print(json.dumps({"job": label, "next": cursor, "total": total}))
                if args.export:
                    for ordinal, payload in db.execute(
                        "SELECT ordinal, payload FROM survivors WHERE label=? ORDER BY ordinal", (label,)
                    ):
                        print(json.dumps({"job": label, "ordinal": ordinal, "result": json.loads(payload)}))
            return
        for job in jobs:
            if args.determinant_cap is not None:
                job.label += f"/det-at-most-{args.determinant_cap}"
            if args.determinant_floor != 1:
                job.label += f"/det-at-least-{args.determinant_floor}"
            print(json.dumps(run_job(
                db, job, args.limit, ExactCache(db), args.batch,
                args.determinant_cap, args.determinant_floor, args.start, args.stop,
            )), flush=True)


if __name__ == "__main__":
    main()
