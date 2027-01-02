"""Assemble the self-contained pdfLaTeX source bundles."""

import re
from pathlib import Path
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo

PAPER = Path(__file__).resolve().parents[1] / "paper"
ARTICLES = (
    "schiffer",
    "exterior-maps",
    "four-receivers",
    "one-or-two",
    "power-of-feedback",
    "one-wave-menu",
    "wall-detail",
    "one-sided",
    "one-tone",
    "second-look",
    "two-drives",
    "one-current",
    "contact-scan",
)


def dependencies(name):
    files = {}
    queue = [name + ".tex"]
    while queue:
        key = queue.pop()
        if key in files:
            continue
        if not re.fullmatch(r"(?:art/)?[a-z0-9-]+\.(?:tex|pdf)", key):
            raise ValueError(key)
        files[key] = (PAPER / key).read_bytes()
        if key.endswith(".tex"):
            tex = files[key].decode()
            for arg in re.findall(r"\\input\{([^}]+)\}", tex):
                if arg != "glyphtounicode":
                    queue.append(arg + ".tex")
            for arg in re.findall(r"\\includegraphics(?:\[.*?\])?\{([^}]+)\}", tex):
                queue.append(f"art/{arg}.pdf")
    if name in ("one-wave-menu", "wall-detail"):
        bundle = ["proofs/receivers.py", "proofs/equator.py", "LICENSE"]
        if name == "one-wave-menu":
            bundle.extend(
                [
                    "proofs/receivers-input.json",
                    "proofs/receiver-plan.json",
                    "proofs/receivers.json",
                    "inverse_physics/receivers.py",
                    "inverse_physics/layers.py",
                    "benchmarks/__init__.py",
                    "benchmarks/receiver_check.py",
                    "benchmarks/receiver_check.json",
                    "benchmarks/receiver_design.py",
                    "benchmarks/receiver_readings.json",
                    "benchmarks/receiver_replay.py",
                    "tests/test_receivers.py",
                ]
            )
            files["inverse_physics/__init__.py"] = b""
        else:
            bundle.extend(["proofs/relative.py", "proofs/relative.json"])
        for filename in bundle:
            files[filename] = (PAPER.parent / filename).read_bytes()
    if name == "power-of-feedback":
        for filename in (
            "proofs/power.py",
            "proofs/power.json",
            "benchmarks/bands.py",
            "benchmarks/bands.json",
            "benchmarks/bands_weak.py",
            "benchmarks/bands_weak.json",
            "benchmarks/__init__.py",
            "inverse_physics/bands.py",
            "inverse_physics/band_solver.py",
            "tests/test_bands.py",
            "LICENSE",
        ):
            files[filename] = (PAPER.parent / filename).read_bytes()
        files["inverse_physics/__init__.py"] = b""
    if name == "one-or-two":
        for filename in ("feedback.py", "feedback.json"):
            files["proofs/" + filename] = (PAPER.parent / "proofs" / filename).read_bytes()
    if name == "four-receivers":
        files["benchmarks/twins.json"] = (PAPER.parent / "benchmarks/twins.json").read_bytes()
        for filename in (
            "equator.py",
            "twins.py",
            "twins.json",
            "twins-input.json",
            "jets.py",
            "jets.json",
            "sweep.py",
            "sweep.json",
        ):
            files["proofs/" + filename] = (PAPER.parent / "proofs" / filename).read_bytes()
    if name == "exterior-maps":
        for filename in (
            "maps.py",
            "maps.json",
            "ends.py",
            "ends.json",
            "poles.py",
            "poles.json",
            "equator.py",
        ):
            files["proofs/" + filename] = (PAPER.parent / "proofs" / filename).read_bytes()
    return files


def main():
    for name in ARTICLES:
        files = dependencies(name)
        target = PAPER / (name + "-source.zip")
        with ZipFile(target, "w") as archive:
            for key in sorted(files):
                z = ZipInfo(key, (2026, 12, 31, 0, 0, 0))
                z.create_system = 3
                z.external_attr = 0o100644 << 16
                archive.writestr(z, files[key], compress_type=ZIP_DEFLATED, compresslevel=9)
        with ZipFile(target) as archive:
            if archive.testzip() or {k: archive.read(k) for k in archive.namelist()} != files:
                raise RuntimeError("bundle mismatch")
        print(target.name, len(files), "files")


if __name__ == "__main__":
    main()
