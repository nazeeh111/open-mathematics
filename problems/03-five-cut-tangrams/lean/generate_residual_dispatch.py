"""Emit the exceptional-position flag and its reduction to residual words."""
from collections import defaultdict
from pathlib import Path


def main():
    root = Path(__file__).resolve().parent
    joins = defaultdict(list)
    positions = set()
    words = {}
    for line in (root / "certificates/residuals.tsv").read_text().splitlines():
        a, b, s, n, word = line.split()
        a, b, s, n = map(int, (a, b, s, n))
        position = (a, b, s, n)
        if (not 0 <= a < 17 or not 0 <= b < 17 or a == b or position in positions
                or not 0 <= s < 256 or not 0 < n <= 180 or len(word) != n
                or any(c not in "01234" for c in word)):
            raise ValueError(f"invalid residual row: {line}")
        positions.add(position)
        index = words.setdefault(word, len(words))
        joins[a, b].append((s, n, index))

    (root / "certificates/residual-word-indices.tsv").write_text(
        "".join(f"{index}\t{word}\n" for word, index in words.items())
    )
    starts = sorted({a for a, _ in joins})
    ends = {a: sorted(b for x, b in joins if x == a) for a in starts}
    flags = ["import Lean", "", "namespace Tangrams.Exceptional", ""]
    matching = [
        "import Window17Data", "", "namespace Tangrams.Exceptional", "",
        "open Upper ConcreteWindow17", "",
        "set_option maxHeartbeats 0",
        "set_option maxRecDepth 16384", "",
        "def windowMatches (a b : Fin 17) (s n : Nat) (stream : Nat → Nat) : Bool :=",
        "  (List.range n).all (fun j => stream j == ReadWindow code a b 0 (s+j))", "",
    ]
    dispatch = [
        "import ResidualFlags", "import ResidualMatch", "import WeightWords", "",
        "namespace Tangrams.Exceptional", "",
        "open Upper ConcreteWindow17", "",
        "set_option maxHeartbeats 0",
        "set_option maxRecDepth 16384", "",
        "private theorem reduceResidual {a b : Fin 17} {s n : Nat} {stream : Nat → Nat}",
        "    (check : windowMatches a b s n stream = true)",
        "    (rejected : ¬ PairedFactor stream 0 n) :",
        "    ¬ PairedFactor (ReadWindow code a b 0) s n := by",
        "  intro paired",
        "  apply rejected",
        "  apply pairedFactor_transfer id _ paired",
        "  intro j hj",
        "  simpa only [Nat.zero_add, id_eq] using",
        "    beq_iff_eq.mp (List.all_eq_true.mp check j (List.mem_range.mpr hj))", "",
    ]
    indexed_words = list(words)
    for a in starts:
        for b in ends[a]:
            cells = joins[a, b]
            entries = ", ".join(f"({s}, {n})" for s, n, _ in cells)
            flags.append(f"def positions_{a}_{b} : List (Nat × Nat) := [{entries}]")
            for s, n, i in cells:
                digits = ", ".join(indexed_words[i])
                matching.extend([
                    f"theorem match_{a}_{b}_{s}_{n} :",
                    f"    windowMatches {a} {b} {s} {n} (fun j => ([{digits}] : List Nat)[j]?.getD 0) = true := by",
                    "  decide +kernel", "",
                ])
                dispatch.extend([
                    f"private theorem reject_{a}_{b}_{s}_{n} :",
                    f"    ¬ PairedFactor (ReadWindow code {a} {b} 0) {s} {n} :=",
                    f"  reduceResidual match_{a}_{b}_{s}_{n} WeightWords.reject_{i}", "",
                ])
            dispatch.extend([
                f"private theorem reject_join_{a}_{b} {{s n : Nat}}",
                f"    (member : (s, n) ∈ positions_{a}_{b}) :",
                f"    ¬ PairedFactor (ReadWindow code {a} {b} 0) s n := by",
                f"  simp only [positions_{a}_{b}, List.mem_cons, List.not_mem_nil, or_false] at member",
            ])
            multiple = len(cells) > 1
            if multiple:
                dispatch.append("  rcases member with " + " | ".join("same" for _ in cells))
            for s, n, _ in cells:
                branch = "  · " if multiple else "  "
                indent = "    " if multiple else "  "
                same = "same" if multiple else "member"
                dispatch.extend([
                    f"{branch}obtain ⟨rfl, rfl⟩ := Prod.mk.inj {same}",
                    f"{indent}exact reject_{a}_{b}_{s}_{n}",
                ])
            dispatch.append("")

        flags.extend(["", f"def row_{a} (b : Fin 17) : List (Nat × Nat) :="])
        for b in ends[a]:
            flags.append(f"  if b = {b} then positions_{a}_{b} else")
        flags.extend(["  []", ""])

        dispatch.extend([
            f"private theorem reject_row_{a} {{b : Fin 17}} {{s n : Nat}}",
            f"    (member : (s, n) ∈ row_{a} b) :",
            f"    ¬ PairedFactor (ReadWindow code {a} b 0) s n := by",
            f"  unfold row_{a} at member",
        ])
        for b in ends[a]:
            dispatch.extend([
                f"  by_cases h{b} : b = {b}",
                f"  · rw [if_pos h{b}] at member",
                f"    subst b; exact reject_join_{a}_{b} member",
                f"  rw [if_neg h{b}] at member",
            ])
        dispatch.extend(["  exact False.elim (List.not_mem_nil member)", ""])

    flags.append("def positions (a b : Fin 17) : List (Nat × Nat) :=")
    for a in starts:
        flags.append(f"  if a = {a} then row_{a} b else")
    flags.extend([
        "  []", "",
        "def flag (a b : Fin 17) (s n : Nat) : Bool := (positions a b).contains (s, n)", "",
        "end Tangrams.Exceptional",
    ])
    dispatch.extend([
        "/-- Every flagged position has a checked residual-word rejection. -/",
        "theorem flag_reject_weighted {a b : Fin 17} {s n : Nat}",
        "    (hit : flag a b s n = true) :",
        "    ¬ PairedFactor (ReadWindow code a b 0) s n := by",
        "  have member := List.contains_iff_mem.mp hit",
        "  change (s, n) ∈ positions a b at member",
        "  unfold positions at member",
    ])
    for a in starts:
        dispatch.extend([
            f"  by_cases h{a} : a = {a}",
            f"  · rw [if_pos h{a}] at member",
            f"    subst a; exact reject_row_{a} member",
            f"  rw [if_neg h{a}] at member",
        ])
    dispatch.extend(["  exact False.elim (List.not_mem_nil member)", "",
                     "#print axioms flag_reject_weighted", "end Tangrams.Exceptional"])
    a, b, s, n = min(positions)
    matching.extend([f"#print axioms match_{a}_{b}_{s}_{n}", "end Tangrams.Exceptional"])
    (root / "ResidualMatch.lean").write_text("\n".join(matching) + "\n")
    (root / "ResidualFlags.lean").write_text("\n".join(flags) + "\n")
    (root / "WeightDispatch.lean").write_text("\n".join(dispatch) + "\n")
    print(f"{len(positions)} positions in {len(joins)} joins mapped to {len(words)} residual words")


if __name__ == "__main__":
    main()
