"""Rebuild the data section in SignParity.lean from the archived TSV.

Only proposes certificates. The Lean kernel independently replays selected lags.
From this directory, with lean-toolchain selected:

    python3 generate_sign_parity.py
    python3 generate_sign_parity.py --length 122
    lean -o Golay.olean Golay.lean
    LEAN_PATH=. lean -o Mirror.olean Mirror.lean
    lean -o SelectorIdentity.olean SelectorIdentity.lean
    LEAN_PATH=. lean -o FromGolay.olean FromGolay.lean
    LEAN_PATH=. lean -j1 -DwarningAsError=true -o SignParity.olean SignParity.lean
    LEAN_PATH=. lean -j1 -DwarningAsError=true SignParity122.lean
"""
from pathlib import Path
import argparse
import hashlib
import json

HERE = Path(__file__).resolve().parent
START = "-- BEGIN GENERATED CERTIFICATES"


def parity_certificate(s, t, n=106):
    u, v = s & ~t, s & t
    candidates = []
    for k in range(1, n):
        ua, va = u & (u >> k), v & (v >> k)
        e = ua.bit_count() + va.bit_count()
        assert not e % 2
        mask = (ua ^ (ua << k)) ^ ((va ^ (va << k)) << n)
        candidates.append((e, k, mask))

    basis = {}
    for edges, k, mask in sorted(candidates):
        rhs, history = (edges // 2) % 2, 1 << k
        while mask:
            pivot = mask.bit_length() - 1
            if pivot not in basis:
                basis[pivot] = mask, rhs, history
                break
            other, value, trace = basis[pivot]
            mask, rhs, history = mask ^ other, rhs ^ value, history ^ trace
        if not mask and rhs:
            return [j for j in range(1, n) if history >> j & 1]
    return None


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--length", type=int, choices=(106, 122, 130), default=106)
    parser.add_argument("--input", type=Path, help="alternative TSV, requires --sha256")
    parser.add_argument("--sha256", help="exact digest of alternative TSV")
    parser.add_argument("--output", type=Path, help="alternative generated module for length 122 or 130")
    args = parser.parse_args()
    n = args.length
    if bool(args.input) != bool(args.sha256):
        parser.error("--input and --sha256 must be supplied together")
    if args.output and n == 106:
        parser.error("106 regeneration uses the hand-written proof in SignParity.lean")
    entries = []
    folder = HERE.parent / "certificates"
    if args.input:
        raw = args.input.read_bytes()
        expected_hash = args.sha256
    else:
        raw = (folder / f"{n}-selectors.tsv").read_bytes()
        expected_hash = json.loads((folder / f"{n}-run.json").read_text())["canonical_tsv_sha256"]
    if hashlib.sha256(raw).hexdigest() != expected_hash:
        raise ValueError("selector table digest differs from the recorded run")
    for line in raw.decode("ascii").splitlines():
        _, s, t = line.split()
        ks = parity_certificate(int(s, 16), int(t, 16), n)
        if ks is not None:
            entries.append((s, t, ks))
    if len(entries) != len({(s, t) for s, t, _ in entries}):
        raise ValueError("duplicate mask pair")
    if n == 106 and len(entries) != 94:
        raise ValueError("unexpected length-106 parity certificate count")
    if n == 106:
        file = HERE / "SignParity.lean"
        before, _ = file.read_text().split(START)
    else:
        file = args.output or HERE / f"SignParity{n}.lean"
        before = "import SignParity\n\nnamespace SignParity\n\n"
    # Limit both the size of each reducible term and the number elaborated
    # concurrently. The aggregate proof reuses opaque kernel-checked facts.
    check = f"check{n}"
    batches = []
    proofs = []
    text = [START, "", "set_option Elab.async false", "",
            f"private def {check} : Nat × Nat × List Nat → Bool := fun (s,t,ks) =>",
            f"  certified {n} (s ^^^ (s &&& t)) (s &&& t) ks", ""]
    for start in range(0, len(entries), 4):
        name = f"batch{n}_{start // 4}"
        proof = name + "_ok"
        batches.append(name)
        proofs.append(proof)
        rows = entries[start:start + 4]
        text.extend([f"private def {name} : List (Nat × Nat × List Nat) := [",
                     ",\n".join(f"  ({s}, {t}, {ks})" for s,t,ks in rows),
                     "]", "", "set_option maxRecDepth 20000 in",
                     "set_option maxHeartbeats 0 in",
                     f"private theorem {proof} : {name}.all {check} = true := by decide", ""])
    text.extend([f"def cases{n} : List (Nat × Nat × List Nat) :=",
                 "  " + " ++\n  ".join(batches), "",
                 f"theorem certificates{n} : cases{n}.all (fun (s,t,ks) =>",
                 f"    certified {n} (s ^^^ (s &&& t)) (s &&& t) ks) = true := by",
                 f"  change cases{n}.all {check} = true",
                 f"  simp only [cases{n}, List.all_append,",
                 "    " + ",\n    ".join(", ".join(proofs[i:i+4]) for i in range(0,len(proofs),4))
                 + ", Bool.and_self]",
                 '', f'theorem excluded{n} (s t : Nat) (ks : List Nat)',
                 f'    (h : (s,t,ks) ∈ cases{n}) (x : Bits) :',
                 f'    ¬Golay.complementary {n} (sparse (s ^^^ (s &&& t)) 0 x)',
                 f'      (sparse (s &&& t) {n} x) := by',
                 f'  exact rejection _ _ _ _ (List.all_eq_true.mp certificates{n} _ h) x',
                 '', f'theorem no_binary_pair{n} (s t : Nat) (ks : List Nat)',
                 f'    (h : (s,t,ks) ∈ cases{n}) (x y : Golay.Row)',
                 f'    (hx : Golay.binary {n} x) (hy : Golay.binary {n} y)',
                 f'    (hs : ∀ i, i<{n} → s.testBit i = decide (x i=y i))',
                 f'    (ht : ∀ i, i<{n} → t.testBit i = decide (x i=y ({n-1}-i))) :',
                 f'    ¬Golay.complementary {n} x y :=',
                 f'  reject_original {n} (by decide) s t ks (List.all_eq_true.mp certificates{n} _ h)',
                 '    x y hx hy hs ht',
                 '', f'#print axioms no_binary_pair{n}',
                 '', f'#print axioms excluded{n}', 'end SignParity', ''])
    file.write_text(before + '\n'.join(text))


if __name__ == '__main__':
    main()
