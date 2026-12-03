"""Certify a positive long-ratio derivative at the true two-slot short optimizer."""

from pathlib import Path
from runpy import run_path


def main():
    if not __debug__:
        raise SystemExit("Run without -O for the short-optimizer bracket checks.")
    problem = Path(__file__).resolve().parents[1].parent
    short = run_path(str(problem / "one-rejection" / "transfer" / "verify.py"))
    one, whole = short["ONE"], short["whole"]
    (p, q), (a, c), _ = short["body"](3, *short["ratio_bracket"](3))
    two, four = whole(2), whole(4)

    def capped(x):
        return four * x - four * x**3 + two * x**4

    theta = (two - p) * a
    if a.high >= theta.low or theta.high >= one.low:
        raise ValueError("Threshold is outside the required gap.")
    online = whole(3) - p * a + c + q * (one - theta)
    prophet = four * c + a * capped(p) + c * capped(q)
    a_prime = a**2 / q
    minus_online_prime = a * (one - q) + a_prime * (p + one + q * (two - p))
    capped_prime = four - whole(12) * p**2 + whole(8) * p**3
    numerator = (
        online * a_prime * (four - capped(p) + capped(q))
        - online * a * capped_prime
        - minus_online_prime * prophet
    )
    if 100 * numerator.low <= 6 * (prophet**2).high:
        raise ArithmeticError("The long derivative lower bound did not hold.")
    print("At the short optimizer, the four-draw ratio derivative in p exceeds 0.06.")


if __name__ == "__main__":
    main()
