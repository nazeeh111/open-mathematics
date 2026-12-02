"""Generate short parity certificates for both mask orders from the canonical 136 table."""
import csv
from pathlib import Path

from generate_sign_parity import parity_certificate

HERE = Path(__file__).resolve().parent
source = HERE.parent / "certificates/136-signs.tsv"
with source.open() as tab:
    entries = []
    for row in csv.DictReader(tab, delimiter="\t"):
        if row["status"] != "parity":
            continue
        a, b = (int(row[key], 16) for key in ("first_hex", "second_hex"))
        choices = []
        for s, t in ((a, b), (b, a)):
            ks = parity_certificate(s, t, 136)
            if ks:
                choices.append((len(ks), s, t, ks))
        size, s, t, ks = min(choices)
        if size <= 3:
            entries.append((s, t, ks))
assert len(entries) == len(set((s,t) for s,t,_ in entries)) == 307
lines = ["import MajoritySigns", "", "namespace ShortSigns136",
         "open SignParity", "set_option Elab.async false", "",
         "private def check : Nat × Nat × List Nat → Bool := fun (s,t,ks) =>",
         "  certified 136 (s ^^^ (s &&& t)) (s &&& t) ks", ""]
batches = []
for i in range(0, len(entries), 8):
    name = f"batch{i//8}"
    batches.append(name)
    lines.extend([f"private def {name} : List (Nat × Nat × List Nat) := [",
                  ",\n".join(f"  (0x{s:x}, 0x{t:x}, {ks})" for s,t,ks in entries[i:i+8]),
                  "]", "set_option maxRecDepth 20000 in", "set_option maxHeartbeats 0 in",
                  f"private theorem {name}_ok : {name}.all check = true := by decide",""])
lines.extend(["def cases : List (Nat × Nat × List Nat) :=", "  "+" ++\n  ".join(batches), "",
              "theorem checked : cases.all check = true := by",
              "  simp only [cases,List.all_append, " + ", ".join(n+"_ok" for n in batches) + ", Bool.and_self]",
              "", "theorem no_binary_pair (s t : Nat) (ks : List Nat) (h : (s,t,ks) ∈ cases) :",
              "    MajoritySigns.Excluded 136 s t ∧ MajoritySigns.Excluded 136 t s := by",
              "  have ok := List.all_eq_true.mp checked _ h",
              "  have bad := reject_original 136 (by decide) s t ks ok",
              "  exact ⟨bad, MajoritySigns.swap _ _ _ bad⟩",
              "", "#print axioms no_binary_pair", "end ShortSigns136",""])
(HERE/"ShortSigns136.lean").write_text("\n".join(lines))
