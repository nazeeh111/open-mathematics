"""Cross-check the affine determinant sieve against direct surgery."""

import argparse
import json
from math import isqrt
from pathlib import Path
import random

from resume import load_jobs, TwistDeterminants


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--samples", type=int, default=128)
    args = parser.parse_args()
    directory = Path(__file__).resolve().parent
    for family in ("atlas-wide", "variation-wide"):
        for job in load_jobs(directory, family):
            rng = random.Random(job.label)
            ordinals = sorted(rng.sample(range(len(job.specs)), min(args.samples, len(job.specs))))
            uncapped = TwistDeterminants(job.link, None)
            capped = TwistDeterminants(job.link, 25)
            cap_matches = 0
            for ordinal in ordinals:
                spec = job.specs[ordinal]
                exact = uncapped.direct(*spec)
                estimate = capped(spec)
                assert uncapped(spec) == exact, (job.label, ordinal)
                assert (isqrt(exact)**2 == exact <= 25) == (isqrt(estimate)**2 == estimate <= 25)
                cap_matches += isqrt(exact)**2 == exact <= 25
            print(json.dumps({
                "job": job.label, "samples": len(ordinals), "direct_cap_matches": cap_matches,
                "affine_fallback_families": sum(value is None for value in uncapped.families.values()),
            }), flush=True)


if __name__ == "__main__":
    main()
