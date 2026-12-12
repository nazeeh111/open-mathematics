"""Create and check the deterministic arXiv source archive."""
from hashlib import sha256
from pathlib import Path
from zipfile import ZipFile, ZipInfo, ZIP_DEFLATED

ROOT = Path(__file__).resolve().parent


def inputs():
    sources = {"anc/README.txt": (ROOT / "ancillary.txt").read_bytes()}
    for p in sorted((ROOT / "paper").rglob("*.tex")):
        sources[p.relative_to(ROOT / "paper").as_posix()] = p.read_bytes()
    for category, pattern in [("lean", "*.lean"), ("checks", "*.py")]:
        for p in sorted((ROOT / category).glob(pattern)):
            sources["anc/" + p.relative_to(ROOT).as_posix()] = p.read_bytes()
    for name in ["lean-toolchain", "lakefile.toml", "lake-manifest.json"]:
        sources["anc/lean/" + name] = (ROOT / "lean" / name).read_bytes()
    return sources


if __name__ == "__main__":
    contents = inputs()
    path = ROOT / "imbalance-arxiv.zip"
    with ZipFile(path, "w") as archive:
        for name, data in sorted(contents.items()):
            entry = ZipInfo(name, (2026,12,12,0,0,0))
            entry.create_system = 3
            entry.external_attr = 0o100644 << 16
            archive.writestr(entry, data, compress_type=ZIP_DEFLATED)
    with ZipFile(path) as archive:
        stored = {name: archive.read(name) for name in archive.namelist()}
        if archive.testzip() or stored != contents:
            raise ValueError("Archived sources differ from the original inputs.")
    print(path.name, len(contents), "files", sha256(path.read_bytes()).hexdigest())
