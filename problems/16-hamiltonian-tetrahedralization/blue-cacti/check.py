"""Rebuild the finite proof of the triangular-cactus theorem."""

import sys
from pathlib import Path

import apertures
import closure
import example
import inverse
import paired
import panels
import profiles
import wheels
from reference import load_forest


def main():
    if not __debug__:
        raise RuntimeError("Run Python with assertions enabled.")
    if len(sys.argv) > 2:
        raise SystemExit("Use check.py [path-to-blue-forests]")
    default = Path(__file__).resolve().parents[1] / "blue-forests"
    peer = load_forest(sys.argv[1] if len(sys.argv) == 2 else default)
    assert profiles.six == peer.SIX and profiles.five == sorted(peer.W)
    assert (profiles.I, profiles.J, profiles.R, profiles.P) == (
        peer.ID,
        peer.J,
        peer.RICH,
        peer.P,
    )
    # Regenerate the bridge bounds and check the exceptional pure chains.
    peer.check_basic()
    old_seeds, strips = peer.pure_cases()
    k2, safe, roots, back, live, initial = peer.contexts(old_seeds)
    peer.repair(roots, back, live, initial)
    print("Forest interface checked.", flush=True)

    # Triangular blocks may occur at arbitrary depths.
    wheels.five_gap()
    wheels.check_orders()
    panels.all_pure()
    rows = closure.language(k2, safe)
    extra = paired.outer(rows[2])
    inverse.certify(extra, safe)
    closure.bands()
    apertures.openings(peer, rows, strips)
    example.check()
    print("All cactus checks passed.", flush=True)


if __name__ == "__main__":
    main()
