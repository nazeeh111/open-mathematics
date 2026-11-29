"""Generate packed endpoint parity bins for the 17-word codebook."""
from pathlib import Path

root = Path(__file__).resolve().parent
words = (root / "../codebook/source17.txt").read_text().splitlines()
assert len(words) == 17 and all(len(word) == 256 for word in words)


def tree(values, lower, index, indent):
    if len(values) == 1:
        return str(values[0])
    split = len(values) // 2
    left = tree(values[:split], lower, index, indent + "  ")
    right = tree(values[split:], lower + split, index, indent + "  ")
    return f"if {index} < {lower + split} then\n{indent}  {left}\n{indent}else\n{indent}  {right}"


with (root / "RangeCoverData.lean").open("w") as f:
    f.write("import Window17Data\n\nnamespace Tangrams.ConcreteRange\n\n")
    for a, word in enumerate(words):
        masks = [0]
        for letter in word:
            masks.append(masks[-1] ^ (1 << int(letter)))
        bins = [[i for i, mask in enumerate(masks) if mask == label] for label in range(32)]
        f.write(f"private def mask{a} (i : Nat) : Nat :=\n  {tree(masks, 0, 'i', '  ')}\n\n")
        f.write(f"private def bin{a} (i : Nat) : List Nat :=\n  {tree(bins, 0, 'i', '  ')}\n\n")
    f.write("def mask (a : Fin 17) (i : Nat) : BitVec 5 :=\n")
    f.write("  BitVec.ofNat 5 (\n    ")
    f.write(tree([f"mask{a} i" for a in range(17)], 0, "a.val", "    "))
    f.write(")\n\n")
    f.write("def bin (a : Fin 17) (label : BitVec 5) : List Nat :=\n  ")
    f.write(tree([f"bin{a} label.toNat" for a in range(17)], 0, "a.val", "  "))
    f.write("\n\nend Tangrams.ConcreteRange\n")
