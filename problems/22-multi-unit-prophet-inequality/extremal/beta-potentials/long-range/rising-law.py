"""Replay an ordinary IID law's ratio alongside exact lower bounds on the infimum."""
from fractions import Fraction
from math import comb
from pathlib import Path
import json


def ratio(atoms, horizon, slots):
    values = [Fraction(0)] * (slots + 1)
    for _ in range(horizon):
        values = [0] + [
            sum(mass * max(values[j], reward + values[j - 1]) for reward, mass in atoms)
            for j in range(1, slots + 1)
        ]
    lower, tail, prophet = 0, Fraction(1), Fraction(0)
    for reward, mass in atoms:
        capped_hits = slots - sum(
            (slots - j) * comb(horizon, j) * tail**j * (1 - tail)**(horizon - j)
            for j in range(slots)
        )
        prophet += (reward - lower) * capped_hits
        lower = reward
        tail -= mass
    return values[-1] / prophet


def main():
    data = json.loads(Path(__file__).with_name("rising-law.json").read_text())
    atoms = [(Fraction(x), Fraction(p)) for x, p in data]
    if atoms != sorted(atoms) or any(x < 0 or p <= 0 for x, p in atoms):
        raise ValueError("The law requires ordered nonnegative rewards and positive masses.")
    if sum(p for _, p in atoms) != 1:
        raise ValueError("The masses must sum to one.")
    short, long = (ratio(atoms, horizon, 3) for horizon in (45, 46))
    # The paired unrestricted replay proves val(3,45) >= this rational floor.
    floor = Fraction(88045562, 10**8)
    if short - floor >= Fraction(52, 100000) or long - short <= Fraction(19, 10**6):
        raise ArithmeticError("Expected strict rational margins did not hold.")
    print("The law is within 0.00052 at 45 draws and its own ratio rises by over 0.000019.")


if __name__ == "__main__":
    main()
