"""Write independently checkable proof chunks and untrusted branch hints."""

from pathlib import Path

NS = "FormulaAvoidability.B5.Marked"


# Select a depth in the checked slot order, the number of groups and a
# modulus for each larger binary check. The partition argument in
# Blocks.lean requires only a positive number of groups.
PARTITIONS = {
    64: (0, 10, 299),
    65: (1, 12, 341),
    66: (0, 6, 391),
    67: (0, 4, 341),
    72: (1, 14, 429),
    73: (0, 4, 319),
    74: (1, 11, 213),
    75: (0, 13, 253),
    80: (1, 3, 296),
    82: (1, 2, 207),
    84: (1, 5, 359),
    86: (1, 3, 274),
    88: (1, 7, 445),
    90: (1, 11, 425),
    92: (1, 12, 349),
    94: (1, 23, 285),
}


def combine(parts, test=None):
    """Join adjacent intervals. Pass literal endpoints for expensive tests."""
    if len(parts) == 1:
        return parts[0][0]
    p = len(parts) // 2
    left = combine(parts[:p], test)
    right = combine(parts[p:], test)
    first = parts[0][1]
    middle = parts[p][1]
    past = parts[-1][2]
    assert middle == parts[p-1][2]
    join = "Checked.join"
    if test:
        join = (f"joinExact {test} {first} {middle-first} {middle} "
                f"{past-middle} {past-first} rfl rfl\n    ")
        return f"({join}{left}\n    {right})"
    return f"({join} {left}\n    {right})"


def partition(out, position):
    depth, count, salt = PARTITIONS[position]
    args = f"{position} {depth} {count} {salt}"
    test = f"(smallInitial {args})"
    parts = []
    for j in range(count):
        name = f"part_{position}_{j}"
        parts.append((name, j, j+1))
        if position == 94:
            proof = "by decide +kernel"
        elif position == 64:
            proof = "by\n  rw [← Filter.masked_eq]\n  decide +kernel"
        else:
            proof = f"partExact {args} {j} (by decide +kernel)"
        out.append(f"private theorem {name} : Checked {test} {j} 1 := {proof}\n")
    joined = combine(parts, None if position in (64, 94) else test)
    return (
        f"mergeInitial (x:={position}) (depth:={depth}) (count:={count}) "
        f"(salt:={salt}) (by decide)\n    {joined}"
    )


def prove_range(out, test, start, stop, batch, guides, exact):
    split = PARTITIONS if test == "flatInitial" else {}
    if stop == start + 1 and start in split:
        return partition(out, start)
    parts = []
    for i in range(start, stop, batch):
        size = min(stop-i, batch)
        # Lean may emit a public auxiliary proof for a private theorem.
        # Distinguish the source indices that overlap the 96 binary cases.
        tag = "sourceCheck" if test == "sourceTest" and i < 96 else "check"
        name = f"{tag}{i}"
        parts.append((name, i, i+size))
        goal = f"private theorem {name} : Checked {test} {i} {size}"
        if i in split:
            assert size == 1
            proof = partition(out, i)
            out.append(f"{goal} :=\n  {proof}\n")
        elif guides is not None:
            data = ",\n    ".join(hex(code) for code in guides[i:i+size])
            out.append(
                f"{goal} :=\n  Guide.rangeExact {i} {size} [\n    {data}] rfl (by decide +kernel)\n"
            )
        elif exact:
            assert test == "flatInitial" and size == 1
            out.append(f"{goal} := startExact {i} (by decide +kernel)\n")
        else:
            out.append(f"{goal} := by decide +kernel\n")
    return combine(parts, test if exact else None)


def module(title, test, start, stop, batch, guides):
    # A few ranges use direct reduction. The alternate proof paths
    # establish exactly the same Checked predicates.
    if test == "sourceTest":
        exact = start not in (0, 48, 1056, 1152)
        if not exact:
            guides = None
        base = "Guided\nimport ExactBlocks" if exact else "Blocks"
    else:
        exact = start not in (0, 64, 94, 95)
        base = "ExactBlocks" if exact else ("MaskFilter" if start == 64 else "Blocks")
    out = [f"""import {base}

/- A consecutive range from generate_checks.py. All equalities are
   checked by kernel reduction without native evaluation. -/

namespace {NS}

set_option maxRecDepth 65536
set_option maxHeartbeats 0

"""]
    proof = prove_range(out, test, start, stop, batch, guides, exact)
    out.append(f"""
theorem {title} : Checked {test} {start} {stop-start} :=
  {proof}

#print axioms {title}

end {NS}
""")
    Path("Checks", title+".lean").write_text("".join(out), encoding="utf8")


def family(kind, test, starts, limit, batch, guides=None):
    assert starts[0] == 0 and starts[-1] < limit
    name = kind.lower() + "_checked"
    parts = []
    for start, stop in zip(starts, starts[1:] + [limit]):
        assert start < stop
        title = f"{kind}{start:04d}"
        module(title, test, start, stop, batch(start), guides)
        parts.append((title, start, stop))
    imports = "".join(f"import Checks.{title}\n" for title, _, _ in parts)
    out = imports + f"""
namespace {NS}

theorem {name} : Checked {test} 0 {limit} :=
  {combine(parts, test)}

#print axioms {name}

end {NS}
"""
    Path("Verify"+kind+".lean").write_text(out, encoding="utf8")


def source_batch(start):
    if start == 0:
        return 3
    return 12 if start in (48, 1056, 1152) else 6


def generate(codes):
    Path("Checks").mkdir(exist_ok=True)
    assert len(codes) == 2873
    family("Source", "sourceTest", [0, 48, *range(96, 2873, 96)], 2873,
           source_batch, codes)
    family("Binary", "flatInitial", [0, 4, 16, 32, 48, *sorted(PARTITIONS), 95],
           96, lambda _: 1)


if __name__ == "__main__":
    from build_guides import generate_source
    from discover import explore
    generate(generate_source(explore()))
