"""Create the concrete window data and checking lemmas from the codebook."""
from argparse import ArgumentParser
from io import StringIO
from pathlib import Path
from itertools import permutations

parser = ArgumentParser(description=__doc__)
parser.add_argument("--source17", action="store_true", help="use the 17-word codebook")
args = parser.parse_args()
root = Path(__file__).resolve().parent
alphabet = 17 if args.source17 else 11
stem = "Window17" if args.source17 else "Window"
namespace = "ConcreteWindow17" if args.source17 else "ConcreteWindow"
candidate = "source17.txt" if args.source17 else "candidate.txt"
words = (root / "../codebook" / candidate).read_text().splitlines()
assert len(words) == alphabet and all(len(word) == 256 for word in words)
assert len(set(words)) == alphabet
windows = {}
for a, b in permutations(range(alphabet), 2):
    pair = words[a] + words[b]
    for offset in range(256):
        number = int(pair[offset:offset + 19], 5)
        label = alphabet * offset + (a if offset < 250 else b)
        assert windows.setdefault(number, label) == label


def search_tree(entries, indent):
    if len(entries) == 1:
        return str(entries[0][1])
    mid = len(entries) // 2
    left = search_tree(entries[:mid], indent + "  ")
    right = search_tree(entries[mid:], indent + "  ")
    return f"if key < {entries[mid][0]} then\n{indent}  {left}\n{indent}else\n{indent}  {right}"


def chunks(values, size):
    return [values[i:i + size] for i in range(0, len(values), size)]


data = sorted(windows.items())
buckets = chunks(data, 256)
with StringIO() as f:
    f.write("import Upper\n\nnamespace Tangrams.ConcreteWindow\n\n")
    f.write("def rowValue (a : Fin 11) : Nat :=\n")
    for i, word in enumerate(words[:-1]):
        f.write(f"  if a.val = {i} then {int(word, 5)} else\n")
    f.write(f"  {int(words[-1], 5)}\n\n")
    f.write("""def code (a : Fin 11) (i : Nat) : Nat :=
  rowValue a / 5 ^ (255 - i) % 5

def next (phase : Nat) : Bool := decide (250 ≤ phase)

def key (a b : Fin 11) (phase : Nat) : Nat :=
  (List.range 19).foldl (fun total j =>
    5 * total + Upper.ReadWindow code a b phase j) 0

def label (a b : Fin 11) (phase : Nat) : Nat :=
  11 * phase + (Upper.Decode next phase a b).val

""")
    for i, bucket in enumerate(buckets):
        f.write(f"private def bucket{i} (key : Nat) : Nat :=\n  {search_tree(bucket, '  ')}\n\n")
    bucket_calls = [(bucket[0][0], f"bucket{i} key") for i, bucket in enumerate(buckets)]
    f.write(f"def decodeKey (key : Nat) : Nat :=\n  {search_tree(bucket_calls, '  ')}\n\n")
    f.write("""def checked (a b : Fin 11) : Bool :=
  (List.range 256).all (fun phase => decodeKey (key a b phase) == label a b phase)

end Tangrams.ConcreteWindow
""")

    (root / (stem + "Data.lean")).write_text(
        f.getvalue().replace("ConcreteWindow", namespace)
        .replace("Fin 11", f"Fin {alphabet}").replace("11 * phase", f"{alphabet} * phase")
    )

with StringIO() as f:
    f.write("""import WindowData

namespace Tangrams.ConcreteWindow

private def interior (a : Fin 11) : Bool :=
  (List.range 238).all (fun phase => decodeKey (key a a phase) == label a a phase)

private def seam (a b : Fin 11) : Bool :=
  (List.range' 238 18).all (fun phase => decodeKey (key a b phase) == label a b phase)

set_option maxRecDepth 16384
set_option maxHeartbeats 0

private theorem cases11 {P : Fin 11 → Prop}
""")
    for i in range(alphabet):
        f.write(f"    (h{i} : P {i})\n")
    f.write("    (a : Fin 11) : P a := by\n")
    equality = " ∨ ".join(f"a.val = {i}" for i in range(alphabet))
    cases = " | ".join(f"h{i}'" for i in range(alphabet))
    f.write(f"  have range : {equality} := by omega\n")
    f.write(f"  rcases range with {cases}\n")
    for i in range(alphabet):
        f.write(f"  · exact (show a = {i} from Fin.ext h{i}').symm ▸ h{i}\n")
    f.write("\n")
    for a in range(alphabet):
        f.write(f"private theorem interior_{a} : interior {a} = true := by decide +kernel\n")
    f.write("\nprivate theorem interior_checked (a : Fin 11) : interior a = true :=\n")
    f.write("  cases11 (P := fun x => interior x = true)\n")
    f.write("    " + " ".join(f"interior_{a}" for a in range(alphabet)) + " a\n\n")
    for a in range(alphabet):
        f.write(f"private theorem seam_checked_{a} (b : Fin 11) (h : ({a} : Fin 11) ≠ b) :\n")
        f.write(f"    seam {a} b = true := by\n")
        f.write(f"  refine cases11 (P := fun x => ({a} : Fin 11) ≠ x → seam {a} x = true)\n")
        f.write("    " + "?_ " * alphabet + "b h\n")
        for b in range(alphabet):
            f.write("  · intro unequal; exact False.elim (unequal rfl)\n" if a == b
                    else "  · intro _; decide +kernel\n")
        f.write("\n")
    f.write("""private theorem seam_checked (a b : Fin 11) (h : a ≠ b) : seam a b = true := by
  refine cases11 (P := fun x => x ≠ b → seam x b = true)
""")
    for group in chunks(list(range(alphabet)), 4):
        f.write("    " + " ".join(f"(seam_checked_{a} b)" for a in group) + "\n")
    f.write("    a h\n\n")
    f.write("""private theorem key_eq {a b c d : Fin 11} {phase phase' : Nat}
    (same : ∀ j < 19, Upper.ReadWindow code a b phase j =
      Upper.ReadWindow code c d phase' j) :
    key a b phase = key c d phase' := by
  have mapped : (List.range 19).map (Upper.ReadWindow code a b phase) =
      (List.range 19).map (Upper.ReadWindow code c d phase') :=
    List.map_congr_left (fun j hj => same j (List.mem_range.mp hj))
  simpa only [key, List.foldl_map, Function.comp_def] using
    congrArg (List.foldl (fun total digit => 5 * total + digit) 0) mapped

private theorem decoded (a b : Fin 11) (unequal : a ≠ b) (phase : Nat)
    (bound : phase < 256) : decodeKey (key a b phase) = label a b phase := by
  by_cases hi : phase < 238
  · have he : key a b phase = key a a phase := by
      apply key_eq
      intro j hj
      simp [Upper.ReadWindow, show phase + j < 256 by omega]
    have hl : label a b phase = label a a phase := by
      simp [label, Upper.Decode, next, show ¬250 ≤ phase by omega]
    rw [he, hl]
    exact beq_iff_eq.mp (List.all_eq_true.mp (interior_checked a) phase
      (List.mem_range.mpr hi))
  · exact beq_iff_eq.mp (List.all_eq_true.mp (seam_checked a b unequal) phase
      (List.mem_range'.mpr ⟨phase - 238, by omega, by omega⟩))

theorem anchored : Upper.Anchored code next := by
  intro a b c d hab hcd phase phase' hp hp' equal
  have labels : label a b phase = label c d phase' :=
    (decoded a b hab phase hp).symm.trans
      ((congrArg decodeKey (key_eq equal)).trans (decoded c d hcd phase' hp'))
  unfold label at labels
  have l := (Upper.Decode next phase a b).isLt
  have r := (Upper.Decode next phase' c d).isLt
  exact ⟨by omega, Fin.ext (by omega)⟩

#print axioms anchored
end Tangrams.ConcreteWindow
""")
    (root / (stem + ".lean")).write_text(
        f.getvalue().replace("WindowData", stem + "Data")
        .replace("ConcreteWindow", namespace)
        .replace("Fin 11", f"Fin {alphabet}").replace("cases11", f"cases{alphabet}")
    )
