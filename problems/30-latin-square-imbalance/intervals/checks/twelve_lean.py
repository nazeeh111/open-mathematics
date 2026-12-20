"""Recreate the Lean input rows. Their correctness is checked inside Lean."""
from pathlib import Path
from twelve import inverse_for


def coefficients():
    lines = []
    for r in range(12):
        X = inverse_for(r)
        for j in range(4):
            terms = []
            for i, coeffs in enumerate(X[j]):
                flip = "false" if i < 4 else "true"
                for degree, c in sorted(coeffs.items()):
                    terms.append(f"(⟨{i % 4},{flip},{degree}⟩,{c})")
            lines.append(f"  | {r}, {j} =>")
            for t in range(0, len(terms), 4):
                lines.append(("    [" if t == 0 else "     ")+
                             ", ".join(terms[t:t+4])+("]" if t+4 >= len(terms) else ","))
    return "\n".join(lines+['  | _, _ => []'])


if __name__ == "__main__":
    src = (Path(__file__).resolve().parents[1]/"lean"/"Twelve.lean").read_text()
    assert "\ndef backward : ℕ → ℕ → Row\n"+coefficients()+"\n" in src
    print("All 48 input rows in Twelve.lean match the integral inverses.")
