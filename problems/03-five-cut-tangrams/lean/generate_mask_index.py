"""Build the packed occurrence index used by Lean's optional greedy backend."""
from collections import defaultdict
from pathlib import Path
import argparse

LEAN = Path(__file__).resolve().parent
CODEWORDS = LEAN.parent / "codebook" / "source17.txt"
HASH = 11400714819323198485


def packed(word):
    return sum(int(digit) << (3 * i) for i, digit in enumerate(word))


def mask_table(word, width):
    positions = defaultdict(list)
    for i in range(len(word) - width + 1):
        positions[packed(word[i:i + width])].append(i)
    table = [0] * 512
    multiple = 0
    multiple_count = 0
    probes = 0
    for key, offsets in positions.items():
        if len(offsets) == 1:
            value = offsets[0] + 1
        else:
            bits = sum(1 << i for i in offsets)
            multiple |= bits << (256 * multiple_count)
            value = 257 + multiple_count
            multiple_count += 1
        slot = ((key * HASH) & ((1 << 64) - 1)) >> 55
        scanned = 1
        while table[slot]:
            slot = (slot + 1) % 512
            scanned += 1
        assert 0 < key + 1 < 1 << 34
        assert 0 < value < 512
        table[slot] = key + 1 | value << 34
        probes = max(probes, scanned)
    slots = sum(cell << (43 * i) for i, cell in enumerate(table))
    return slots, multiple, probes


def generate(words, module, smoke):
    namespace = "MaskIndexSmoke" if smoke else "MaskIndexConcrete"
    lines = [
        "import MaskIndex",
        "import MaskIndexRepeat",
        "import Repeat17",
        "",
        f"namespace Tangrams.{namespace}",
        "open MaskIndex",
        "",
        "def row (a : Fin 17) : Nat :=",
        "  match a.val with",
    ]
    for a, word in enumerate(words):
        lines.append(f"  | {a} => {hex(packed(word))}")
    lines.append("  | _ => 0")
    for a, word in enumerate(words):
        lines += ["", f"private def table{a} : Nat → HashRow"]
        for width in range(1, 12):
            slots, multiple, probes = mask_table(word, width)
            lines.append(f"  | {width} => ⟨{hex(slots)}, {hex(multiple)}, {probes}⟩")
        lines.append("  | _ => {}")
    lines.extend(["", "def index (a : Fin 17) (k key : Nat) : Nat :=",
                  "  let table := match a.val with"])
    for a in range(len(words)):
        lines.append(f"    | {a} => table{a} k")
    lines.extend(["    | _ => {}", "  table.lookup key", "",
                  "set_option maxRecDepth 32768", "set_option maxHeartbeats 0",
                  "set_option exponentiation.threshold 1024"])
    if smoke:
        lines.extend(["",
                      "theorem smokeRow : checkRow row index (0 : Fin 17) = true := by decide +kernel",
                      "#print axioms smokeRow"])
    else:
        lines.extend(["",
            "private def rowVerified (a : Fin 17) : Prop :=\n"
            "  row a < 2^768 ∧ checkDigits row ConcreteWindow17.code a = true ∧\n"
            "    checkRow row index a = true",
            "private instance (a : Fin 17) : Decidable (rowVerified a) := by\n"
            "  unfold rowVerified\n"
            "  infer_instance",
        ])
        for a in range(len(words)):
            lines.append(f"private theorem row{a}Checked : rowVerified {a} := by decide +kernel")
        branches = " ∨ ".join(f"a.val = {i}" for i in range(len(words)))
        labels = " | ".join(f"h{i}" for i in range(len(words)))
        lines.extend(["", "private theorem rowsVerified (a : Fin 17) : rowVerified a := by",
                      f"  have branch : {branches} := by omega",
                      f"  rcases branch with {labels}"])
        for a in range(len(words)):
            lines.append(f"  · exact (show a = {a} from Fin.ext h{a}).symm ▸ row{a}Checked")
        lines.extend(["",
            "theorem rowsFit : RowsFit row := fun a => (rowsVerified a).1",
            "",
            "theorem digits : DigitsSound row ConcreteWindow17.code :=",
            "  checkDigits_sound (fun a => (rowsVerified a).2.1)",
            "",
            "theorem indexSound : IndexSound row index :=",
            "  checkRow_sound (fun a => (rowsVerified a).2.2)",
            "",
            "theorem rawBit (a b : Fin 17) {p q k : Nat}",
            "    (pFit : p+k ≤ 512) (qFit : q+k ≤ 512) (positive : 0 < k) (short : k ≤ 11)",
            "    (equal : Upper.EqualWindows (Upper.ReadWindow ConcreteWindow17.code a b 0) p q k) :",
            "    (queryRaw row index a b p k).testBit q = true :=",
            "  rawBit_sound rowsFit digits indexSound a b pFit qFit positive short equal",
            "",
            "theorem sound (a b : Fin 17) (different : a ≠ b) {start length pos k : Nat}",
            "    (total : start + length ≤ 512) (cutoff : length ≤ 180)",
            "    (mate : Greedy.HasMate (Upper.ReadWindow ConcreteWindow17.code a b 0) start length pos k) :",
            "    possible row index a b start length pos k = true :=",
            "  possible_sound rowsFit digits indexSound a b total",
            "    (mate_size_le_eleven RepeatFilter17.phase_buckets a b different total cutoff) mate",
            "",
            "#print axioms sound",
        ])
    lines.extend(["", f"end Tangrams.{namespace}", ""])
    module.write_text("\n".join(lines))


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--smoke", action="store_true")
    args = parser.parse_args()
    words = CODEWORDS.read_text().splitlines()
    assert len(words) == 17 and all(len(word) == 256 for word in words)
    if args.smoke:
        generate(words[:2], LEAN / "MaskIndexSmoke.lean", True)
    else:
        generate(words, LEAN / "MaskIndexData.lean", False)
