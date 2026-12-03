"""Generate Baseline48Data.lean deterministically from the exact JSON scheme."""
import json
from fractions import Fraction
from math import lcm
from pathlib import Path

HERE = Path(__file__).resolve().parent


def rational(value):
    if type(value) not in (int, str):
        raise ValueError("Expected an integer or rational string")
    return Fraction(value)


def main():
    terms = json.loads((HERE.parent / "baseline48.json").read_text())
    if len(terms) != 48 or any(len(term) != 3 or any(len(row) != 16 for row in term)
                               for term in terms):
        raise ValueError("Expected 48 triples of length-16 vectors")
    lines = [
        "import ExactCoefficient",
        "",
        "-- Generated from baseline48.json by generate_baseline.py.",
        "namespace RationalMatrixMultiplication",
        "",
    ]
    for component, name in enumerate(("baselineU", "baselineV", "baselineW")):
        values = [rational(entry) for term in terms for entry in term[component]]
        denominator = lcm(*(value.denominator for value in values))
        numerators = [int(value * denominator) for value in values]
        offset = -min(numerators)
        if max(numerators) + offset > 25:
            raise ValueError("Scaled coefficient range exceeds the encoding")
        encoded = "".join(chr(ord("A") + value + offset) for value in numerators)
        lines.extend([
            f'private def {name}Bytes : ByteArray := "{encoded}".toUTF8',
            "",
            f"def {name} (t : Fin 48) (x : Index) : ℚ :=",
            f"  let code := ({name}Bytes[16 * t.val + 4 * x.1.val + x.2.val]!).toNat",
            f"  ((Int.ofNat code - {ord('A') + offset} : ℤ) : ℚ) / {denominator}",
            "",
        ])
    lines.append("end RationalMatrixMultiplication")
    (HERE / "Baseline48Data.lean").write_text("\n".join(lines) + "\n")


if __name__ == "__main__":
    main()
