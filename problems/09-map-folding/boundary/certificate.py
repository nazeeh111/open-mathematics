"""Translate a successful interval trace to Lean using the certified writing rules.

The generator is untrusted. Lean verifies the chosen rules, endpoints,
balances, inequalities, crease bits and the final physical-language claim.
"""
from argparse import ArgumentParser

from interval import derive


def integer(s):
    return str(s) if s >= 0 else f"({s})"


def lean(bits, *, separate=False):
    """Use a separate theorem per node to bound the size of large proofs."""
    result = derive(bits)
    if result is None:
        raise ValueError("The interval test did not produce a positive certificate.")
    k, word, root = result
    n = (len(bits) + 2) // 3
    code = ", ".join("true" if x == "1" else "false" for x in bits)
    namespace = "LargeInput" if separate else "Example"
    yield "import WordWrite"
    if separate:
        yield "set_option maxRecDepth 16384"
        yield "set_option maxHeartbeats 20000000"
    yield ""
    yield f"/-! Interval derivation for the physical input {bits}."
    yield f"The selected anchor is {k} and the trial word is {word}. -/"
    yield f"namespace Morgan.Packed.{namespace}"
    yield "open Comb ThreeRows.Bounded.Bits ThreeRows.Rectangles"
    yield ""
    yield f"def input : Word := #[{code}]"
    yield f"abbrev o := layout (strip input) {k}"
    yield ""
    if separate:
        yield """def locallyValid : Nat → Bool
  | 0 => true
  | i+1 => locallyValid i && (vertex input i == 1)

theorem at_vertex {m i : Nat} (h : locallyValid m = true) (e : i<m) :
    vertex input i = 1 := by
  induction m with
  | zero => omega
  | succ m ih =>
    simp [locallyValid] at h
    by_cases b : i=m
    · exact b.symm ▸ h.2
    exact ih h.1 (by omega)
"""
        yield f"theorem valid : locallyValid {n-1} = true := by decide +kernel"
        yield ""
    else:
        yield "theorem accepted : Boundary.marked input := by"
        yield f"  refine of_full_interval (k := {k}) (by decide) ?_ ?_ ?_"
        yield "  · intro i hi"
        yield f"    change i+1 < {n} at hi"
        yield f"    have h : ∀ j : Fin {n-1}, vertex input j.val = 1 := by decide"
        yield "    exact h ⟨i, by omega⟩"
        yield "  · exact ⟨by decide, by decide, by decide, by decide⟩"
        yield "  · -- Each line below uses one rule of the interval test."
    names = {}
    # d is a comparison of concrete data. b is a two-sided bound.
    guards = {
        "leaf": "ddb", "free": "db", "pass": "dd", "skip_left": "dd",
        "skip_pos": "ddbbd", "skip_neg": "ddbbd",
        "middle_pos": "dbddd", "middle_neg": "dbbdddd",
        "upper_pos": "dbddd", "upper_neg": "dbdddbd",
        "lower_pos": "ddddb", "lower_neg": "ddddbd",
    }
    for idx, entry in enumerate(root.walk()):
        name = f"h{idx}"
        i, j, s, r = entry.start, entry.stop, entry.balance, entry.rule
        args = ["(o := o)"]
        if r not in {"free", "skip_left"}:
            args.append(f"(i := {i})")
        if r != "leaf":
            stop = j-1 if r in {"pass", "free", "skip_pos", "skip_left", "upper_neg", "lower_pos"} else j
            args.append(f"(j := {stop})")
        if len(entry.children) == 2:
            left, right = entry.children
            args.append(f"(z := {left.stop})")
            if r.startswith("upper"):
                args.append(f"(t := {integer(left.balance)})")
            if r == "middle_neg":
                args.append(f"(t := {integer(right.balance)})")
        if r not in {"pass", "skip_left", "upper_pos"}:
            request = entry.children[0].balance if r.startswith("skip") else s
            args.append(f"(s := {integer(request)})")
        proof = ["⟨by decide, by decide, by decide⟩"]
        proof.extend("(by decide)" if g == "d" else "⟨by decide, by decide⟩" for g in guards[r])
        kids = [names[id(t)] for t in entry.children]
        declaration = "theorem" if separate else "    have"
        yield f"{declaration} {name} : Free o {i} {j} {integer(s)} :="
        yield f"      write_{r} " + " ".join(args)
        if separate:
            proof = [test.replace("by decide", "by decide +kernel") for test in proof]
        yield "        " + " ".join(proof + kids)
        if separate:
            yield ""
        names[id(entry)] = name
    if separate:
        yield "theorem accepted : Boundary.marked input := by"
        yield f"  refine of_full_interval (k := {k}) (by decide) ?_ ?_ ?_"
        yield "  · intro i hi"
        yield f"    change i+1 < {n} at hi"
        yield "    exact at_vertex valid (by omega)"
        yield "  · exact ⟨by decide, by decide, by decide, by decide⟩"
        yield "  · exact " + names[id(root)]
    else:
        yield "    exact " + names[id(root)]
    yield ""
    yield "theorem folds : atHeight 2 input := sound input accepted"
    yield ""
    yield "#print axioms accepted"
    yield "#print axioms folds"
    yield f"end Morgan.Packed.{namespace}"


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bits", help="physical word accepted by the interval test")
    parser.add_argument("--separate", action="store_true",
                        help="emit independent rule theorems for large derivations")
    args = parser.parse_args()
    try:
        print("\n".join(lean(args.bits, separate=args.separate)))
    except ValueError as error:
        parser.error(str(error))
