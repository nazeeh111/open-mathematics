"""Audit the uniform-cost and graph threshold statements in Lean 4.19.

Run after building Direct.FairReal with the pinned Lean toolchain.
This reuses the project's negative-test driver and kernel replay.
"""
import argparse
from pathlib import Path
import subprocess
import check_probes as audit


BASE = Path(__file__).resolve().parent
MODULE = "FairAcceptance"
HALF = "HalfAcceptance"
GRID = "ThresholdAcceptance"
GRID_CHANGES = [
    ("independent probes", "Q.run G = f G x", "Q.run G = f (fun _ => false) x"),
    ("test count", "height Q ≤ budget", "height Q ≤ budget+1"),
    ("yes size", "T.leaves ≤ s ∧", "T.leaves ≤ 2*s ∧"),
    ("grid comparison", "4*M*q h+h*h", "4*M*q h+h"),
    ("accuracy", "≤ p * Fintype.card", "≤ 2*p * Fintype.card"),
    ("input bound", "≤ 1+(h*h).log2^2", "≤ 1+(h*h).log2"),
    ("amplification", "(10*A*8^j)", "(9*A*8^j)"),
    ("real error", "ε * (Fintype.card", "(ε/2) * (Fintype.card"),
    ("positive margin", "(1/2-δ) *", "(1/2+δ) *"),
]
HALF_CHANGES = [
    ("half edge budget", "depth Q ≤ N/2", "depth Q ≤ N/3"),
    ("allowed error", "2*A*(univ.filter", "A*(univ.filter"),
    ("small tree limit", "T.leaves ≤ 2*N ∧ ∀ x, T.run x = f y x) ∧\n      ∀ T",
     "T.leaves ≤ N ∧ ∀ x, T.run x = f y x) ∧\n      ∀ T"),
    ("large tree limit", "→ (2*N)^a < T.leaves := by", "→ (2*N)^(a+1) < T.leaves := by"),
    ("all edge sets", "∀ y, Q.run y = f y x) ∧\n      (∀ y",
     "∀ y, Q.run y = f (fun _ => false) x) ∧\n      (∀ y"),
    ("sign flip", "Option.elim · true x)) ∧\n      (∀ y",
     "Option.elim · false x)) ∧\n      (∀ y"),
    ("nearby budgets", "2*M*N ≤ 4*M*q+N", "2*M*N ≤ 4*M*q+2*N"),
]
CHANGES = [
    ("nonnegative tape weights", "hp : ∀ r, 0 ≤ p r", "hp : ∀ r, -1 ≤ p r"),
    ("input length", "12^(j+1)",
     "13^(j+1)"),
    ("balance", "2 * (univ.filter fun x => (stage j).target x = true).card",
     "3 * (univ.filter fun x => (stage j).target x = true).card"),
    ("partition width", "(S x).card = 4^(j+1)",
     "(S x).card = 3^(j+1)"),
    ("certificate minimum", "4^(j+1) ≤ T.card",
     "5^(j+1) ≤ T.card"),
    ("exact cost", "(9/2:ℚ)^(j+1) * Fintype.card",
     "(8/2:ℚ)^(j+1) * Fintype.card"),
    ("error coefficient", "2 * ((univ.filter fun x => T.run x",
     "3 * ((univ.filter fun x => T.run x"),
    ("leaf exponent", "2^(9^(j+1) *",
     "2^(10^(j+1) *"),
    ("output allowance", "T.leaves ≤ 2^k",
     "T.leaves ≤ 4^k"),
    ("error threshold", "(few : 3 *",
     "(few : 2 *"),
]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--only", choices=("test", "replay"))
    opts = parser.parse_args()
    if opts.only in (None, "test"):
        # The driver closes each noncomputable section and isolates
        # every altered statement in a fresh namespace.
        for module, changes in ((MODULE, CHANGES), (HALF, HALF_CHANGES),
                                (GRID, GRID_CHANGES)):
            audit.positive(module)
            audit.CASES[module] = changes
            audit.negative(module)
    if opts.only in (None, "replay"):
        subprocess.run([*audit.LEAN, "--run", "Replay.lean", "uniform"],
                       cwd=BASE, check=True)


if __name__ == "__main__":
    main()
