"""Package the paper and its exact checks in a deterministic source archive."""

from pathlib import Path
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo

FILES = (
    "BinaryGrid.lean",
    "Duality.lean",
    "MatrixTest.lean",
    "Moments.lean",
    "README.md",
    "Replacement.lean",
    "Sector.lean",
    "Transpose.lean",
    "Truncation.lean",
    "check_algebra.py",
    "check_copies.py",
    "check_dense.py",
    "check_dual.py",
    "check_fields.py",
    "check_five.py",
    "check_interpolation.py",
    "check_lift.py",
    "check_parameters.py",
    "check_powers.py",
    "check_reductions.py",
    "check_spaces.py",
    "check_span.py",
    "check_support.py",
    "check_surplus.py",
    "check_trace.py",
    "check_counts.py",
    "check_four.py",
    "check_hull.py",
    "check_graph_fields.py",
    "check_graph.py",
    "check_scope.py",
    "check_eight.py",
    "check_cubic.py",
    "check_columns.py",
    "check_elementary.py",
    "check_shapes.py",
    "check_gap.py",
    "check_odd.py",
    "check_second.py",
    "expected.txt",
    "lean_replay.py",
    "replay.py",
)

COMPLETE = (
    "Blocks.lean",
    "Low.lean",
    "Sharp.lean",
    "Answers.lean",
    "Consequences.lean",
    "Coordinate.lean",
    "Deficiency.lean",
    "DualCount.lean",
    "DualDensity.lean",
    "Duality.lean",
    "GridTransfer.lean",
    "Indexed.lean",
    "ListTheorem.lean",
    "NumberChecks.lean",
    "OddNumbers.lean",
    "Next.lean",
    "Original.lean",
    "README.md",
    "RelationTransfer.lean",
    "Selected.lean",
    "Temporary.lean",
    "Top.lean",
    "Transport.lean",
    "Transpose.lean",
    "Truncation.lean",
    "axioms.txt",
    "lake-manifest.json",
    "lakefile.toml",
    "lean-toolchain",
    "partition.py",
    "replay.py",
    "upstream/LICENSE",
    "upstream/NOTICE",
    "upstream/WangYang.lean",
)


def build():
    root = Path(__file__).resolve().parent
    anc = root / "verification"
    files = {f"anc/{name}": anc / name for name in FILES}
    files.update({f"anc/complete/{f}": root / "complete" / f for f in COMPLETE})
    files["graded.tex"] = root / "graded.tex"
    payload = {name: src.read_bytes() for name, src in sorted(files.items())}
    with ZipFile(root / "graded-arxiv.zip", "w") as archive:
        for name, data in payload.items():
            entry = ZipInfo(name, (2026, 12, 29, 0, 0, 0))
            entry.create_system = 3
            entry.external_attr = 0o100644 << 16
            archive.writestr(entry, data, compress_type=ZIP_DEFLATED)


if __name__ == "__main__":
    build()
