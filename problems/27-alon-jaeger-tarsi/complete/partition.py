"""Reconstitute the exact public file and split its proof at command boundaries."""

from hashlib import sha256
from pathlib import Path

ROOT = Path(__file__).resolve().parent
PUBLIC_SHA256 = "74d6b1934dbd8bf19c18bd983c421b87a257798e1c6771a7388452bf5fe3a3c1"
REMOVED_IMPORT = b"import OMAStatements.S_opg_a_nowhere_zero_point_in_a_linear_mapping\n"
REMOVED_WRAPPER = (
    b"theorem OMA.solution : type_of% @OMA.S_opg_a_nowhere_zero_point_in_a_linear_mapping.main"
    b" := AJT.theorem_ajt_all\n"
)
NOTICE = (
    b"/- Adapted from @yhay81, Left to Solve, commit 15bebe1643f6bbf5b1bcf75efe63c018504393c8.\n"
    b"   Apache-2.0. See LICENSE and NOTICE. We removed the challenge import and the\n"
    b"   final OMA.solution wrapper. All mathematical declarations are unchanged. -/\n"
)
# Inclusive last lines of blocks after dropping the original first and last lines.
CUTS = (2199, 4001, 5161, 6338, 7713, 8608)
PARTS = tuple(f"WYPart{i}" for i in range(1, len(CUTS))) + ("WangYang",)


def source():
    saved = (ROOT / "upstream/WangYang.lean").read_bytes()
    if not saved.startswith(NOTICE):
        raise ValueError("Missing modification notice")
    proof = saved[len(NOTICE):]
    original = REMOVED_IMPORT + proof + REMOVED_WRAPPER
    if sha256(original).hexdigest() != PUBLIC_SHA256:
        raise ValueError("Reconstructed file differs from the pinned upstream proof")
    return proof


def sources():
    """Reuse the namespace and notation, never a prior proof object."""
    lines = source().splitlines(keepends=True)
    start, end = 32, len(lines) - 2
    if end != CUTS[-1] or lines[-2:] != [b"end\n", b"end AJT\n"]:
        raise ValueError("Unexpected proof layout")
    previous = "Mathlib"
    for name, stop in zip(PARTS, CUTS, strict=True):
        block = [NOTICE, f"import {previous}\n".encode(), *lines[1:32]]
        if start > 2199:
            block.append(lines[2199])  # open scoped Classical
        block.extend(lines[start:stop])
        block.extend(lines[end:])
        yield name, b"".join(block)
        previous, start = name, stop
