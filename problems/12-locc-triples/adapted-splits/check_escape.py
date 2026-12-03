"""Certify one hollow ray in each initiating direction on the nine-split input."""
from fractions import Fraction
from itertools import permutations
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "feedback-chart/pencil"))
sys.path.insert(0, str(HERE.parent))
from balanced_inputs import encodings
from check_hollow_sections import adjoint, certify, interval, product

PARAMETERS = (2, 3, 4, 1, 2, 3, -1, 2, -3)
CENTERS = (
    ((423729523254, 524575275802), (-103301564596, -72956625489),
     (101179152108, 36933353912)),
    ((-14623467771, 739286741177), (483028356066, 179730890831),
     (-436298303637, 333716192278)),
)


def verify(gates, center):
    gates = [[[(interval(a), interval(b)) for a, b in row] for row in gate]
             for gate in gates]
    relatives = [product(adjoint(gates[i]), gates[j]) for i, j in permutations(range(3), 2)]
    x = [(Fraction(a, 10**12), Fraction(b, 10**12)) for a, b in center]
    y = [(a, -b) for a, b in x]
    certify(relatives, ((0, x), (0, y)))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("verification requires assertions")
    gates = encodings(PARAMETERS)
    verify(gates, CENTERS[0])
    verify([list(zip(*gate)) for gate in gates], CENTERS[1])
    print("Certified a physical hollow ray for each initiating party.")
