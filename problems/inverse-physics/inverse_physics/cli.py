"""Run or replay a portable JSON experiment library."""

import argparse
import json
from pathlib import Path

from .core import Instrument


def run(spec, observations=(), pair=None, fixed=False, greedy=False):
    lab = Instrument.from_dict(spec)
    state = lab.full
    trace = []
    for name, value in observations:
        before = lab.predict(name, state)
        state = lab.observe(name, value, state)
        trace.append(
            {
                "test": name,
                "observed": value,
                "prior": {w: b.encode() for w, b in before.items()},
                "survivors": lab.names(state),
            }
        )
    result = {"trace": trace, "compatible": lab.names(state), "reports": lab.accepted(state)}
    if pair:
        if any(w not in result["compatible"] for w in pair):
            raise ValueError("pair must belong to the current evidence set")
        result["cheapest_pair"] = lab.cheapest_pair(*pair)
    if fixed:
        result["fixed"] = lab.fixed(state).encode()
    if greedy:
        name = lab.greedy(state)
        result["heuristic"] = name
    else:
        plan = lab.adaptive(state)
        name = plan.tests[0] if plan.tests else None
        result["adaptive"] = plan.encode()
    if name:
        result["next"] = name
        result["before_measurement"] = {w: b.encode() for w, b in lab.predict(name, state).items()}
    elif not result["reports"]:
        result["reason"] = "An incompatible group admits a common reply to every test."
        result["witness"] = lab.obstruction_witness(state)
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("library", type=Path, help="JSON world and experiment table")
    parser.add_argument(
        "--observe",
        action="append",
        default=[],
        nargs=2,
        metavar=("TEST", "VALUE"),
        help="use comma-separated coordinates for a vector",
    )
    parser.add_argument("--pair", nargs=2)
    parser.add_argument("--fixed", action="store_true")
    parser.add_argument("--greedy", action="store_true")
    args = parser.parse_args()
    try:
        spec = json.loads(args.library.read_text())
        obs = [(name, v.split(",")) for name, v in args.observe]
        print(json.dumps(run(spec, obs, args.pair, args.fixed, args.greedy), indent=2))
    except (ValueError, TypeError, KeyError, ZeroDivisionError, OSError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
