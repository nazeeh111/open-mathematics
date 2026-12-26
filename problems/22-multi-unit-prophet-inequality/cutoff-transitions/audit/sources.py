"""In-memory source mutation and input identity checks for the standalone project."""

from pathlib import Path
from hashlib import sha256
from unittest.mock import patch


def run(root):
    template = (root / "anc/verify.sh").read_text()
    code = template.split("python3 -I -B - <<'PY'\n")[1].split("\nPY\n")[0]
    if "REPLACE_TREE" in code or "inventory" not in code:
        raise ValueError("missing source check")
    digest = sha256((root / "audit/lean.sha256").read_bytes()).hexdigest()
    if digest not in code:
        raise ValueError("standalone and archive inventory checks disagree")
    alternate = (
        root / "project"
        if (root / "project").is_dir()
        else root.parent / "monotonicity/lean"
    )
    files = {
        Path(v.split("  ", 1)[1][4:])
        for v in (root / "audit/lean.sha256").read_text().splitlines()
    }

    def read_path(f):
        if f == Path("lean/Prophet58.lean"):
            return b"import Prophet58.BoundaryComplete\nimport Prophet58.BoundaryUnique\n"
        return (alternate / f.relative_to("lean")).read_bytes()

    raw = {p: read_path(p) for p in files}
    target = Path("lean/Prophet58/BoundaryTable15.lean")

    def verify(candidate, expected):
        with (
            patch.object(
                Path,
                "glob",
                return_value=sorted(p for p in candidate if len(p.parts) == 3),
            ),
            patch.object(Path, "read_bytes", lambda p: candidate[p]),
        ):
            try:
                exec(code, {})
            except SystemExit as s:
                if expected or "source or version mismatch" not in str(s):
                    raise
            else:
                if not expected:
                    raise ValueError("accepted an altered source inventory")

    verify(raw, True)
    verify({p: v for p, v in raw.items() if p != target}, False)
    variant = dict(raw)
    variant[target] += b"\n"
    verify(variant, False)
    print("Rejected one omitted module and one changed byte")


if __name__ == "__main__":
    run(Path(__file__).resolve().parent.parent)
