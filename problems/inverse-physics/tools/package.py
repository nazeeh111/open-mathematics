"""Build a self-contained source distribution without working files or environments."""

import hashlib
from pathlib import Path
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo

ROOT = Path(__file__).resolve().parents[1]
TOP = "inverse-physics"
SUFFIXES = {
    "benchmarks": ("py", "json"),
    "demo": ("html", "css", "js", "md"),
    "docs": ("md", "gif", "png"),
    "examples": ("json",),
    "inverse_physics": ("py",),
    "paper": ("py", "tex", "pdf", "sh", "zip"),
    "paper/art": ("pdf",),
    "proofs": ("py", "json"),
    "review": ("md",),
    "tests": ("py", "cjs"),
    "tools": ("py",),
}


def sources():
    names = {
        ".gitattributes",
        ".gitignore",
        "BRIEF.md",
        "README.md",
        "LICENSE",
        "THIRD_PARTY.md",
        "pyproject.toml",
    }
    for folder, exts in SUFFIXES.items():
        for ext in exts:
            for p in (ROOT / folder).glob("*." + ext):
                if ext == "zip" and p.name not in {
                    "one-current-source.zip",
                    "contact-scan-source.zip",
                    "schiffer-source.zip",
                    "exterior-maps-source.zip",
                    "four-receivers-source.zip",
                    "one-or-two-source.zip",
                    "power-of-feedback-source.zip",
                    "one-wave-menu-source.zip",
                    "wall-detail-source.zip",
                    "one-sided-source.zip",
                    "one-tone-source.zip",
                    "second-look-source.zip",
                    "two-drives-source.zip",
                }:
                    continue
                if p.is_file() and not p.is_symlink() and not p.name.startswith("."):
                    names.add(p.relative_to(ROOT).as_posix())
    return {s: (ROOT / s).read_bytes() for s in sorted(names)}


def main():
    if not (ROOT / "tools/verify.py").exists():
        raise SystemExit("missing verifier")
    contents = sources()
    contents["SHA256SUMS"] = (
        "".join(hashlib.sha256(v).hexdigest() + "  " + k + "\n" for k, v in contents.items())
    ).encode()
    out = ROOT / "release"
    out.mkdir(exist_ok=True)
    zipname = out / "inverse-physics-source.zip"
    with ZipFile(zipname, "w", compression=ZIP_DEFLATED, compresslevel=9) as f:
        for name, value in contents.items():
            z = ZipInfo(TOP + "/" + name, (2026, 12, 30, 0, 0, 0))
            z.create_system = 3
            z.external_attr = 0o100644 << 16
            f.writestr(z, value, compress_type=ZIP_DEFLATED, compresslevel=9)
    with ZipFile(zipname) as f:
        if f.testzip() is not None or len(f.infolist()) != len(contents):
            raise SystemExit("archive check failed")
        for name, value in contents.items():
            if f.read(TOP + "/" + name) != value:
                raise SystemExit("file mismatch: " + name)
    digest = hashlib.sha256(zipname.read_bytes()).hexdigest()
    (out / (zipname.name + ".sha256")).write_text(digest + "  " + zipname.name + "\n")
    print(len(contents), "entries", zipname.stat().st_size, "bytes", digest)


if __name__ == "__main__":
    main()
