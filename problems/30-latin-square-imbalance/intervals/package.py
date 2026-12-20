"""Build reproducible arXiv source archives containing the shared checks."""
from hashlib import sha256
from pathlib import Path
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo
import re

ROOT = Path(__file__).resolve().parent
FOUNDATIONS = ("Balance", "Equality", "Cyclic", "Witnesses",
               "CutForm", "Frame", "HalfCuts", "Partition")


def shared_files():
    result = {}
    for name in FOUNDATIONS:
        path = ROOT.parent/"lean"/(name+".lean")
        result["anc/lean/"+path.name] = path.read_bytes()
    files = list((ROOT/"lean").glob("*.lean"))
    files += list((ROOT/"checks").glob("*.py"))
    for f in ("lakefile.toml", "lake-manifest.json", "lean-toolchain"):
        files.append(ROOT/"lean"/f)
    for path in files:
        result["anc/intervals/"+path.relative_to(ROOT).as_posix()] = path.read_bytes()
    return result


def paper(folder, name, shared):
    main = name+".tex"
    files = shared.copy()
    files["anc/README.txt"] = (("Main file  "+main+"\n\n").encode() +
                                (ROOT/"ancillary.txt").read_bytes())
    seen = set()
    todo = [main]
    while todo:
        leaf = todo.pop()
        if leaf in seen:
            raise ValueError("Unexpected repeated input "+leaf)
        seen.add(leaf)
        path = folder/leaf
        files[leaf] = path.read_bytes()
        for child in re.findall(r"\\input\{(\w+)\}", files[leaf].decode()):
            todo.append(child+".tex")
    if seen != {p.name for p in folder.glob("*.tex")}:
        raise ValueError("Check TeX input closure")
    dest = folder/(name+"-arxiv.zip")
    with ZipFile(dest, "w") as archive:
        for leaf, data in sorted(files.items()):
            entry = ZipInfo(leaf, (2026, 12, 16, 0, 0, 0))
            entry.create_system = 3
            entry.external_attr = 0o100644 << 16
            archive.writestr(entry, data, compress_type=ZIP_DEFLATED)
    with ZipFile(dest) as archive:
        if archive.testzip() or archive.namelist() != sorted(files):
            raise ValueError("Invalid archive contents")
        for leaf, data in files.items():
            if archive.read(leaf) != data:
                raise ValueError("Contents changed at "+leaf)
    print(dest.name, len(files), "files", sha256(dest.read_bytes()).hexdigest())


if __name__ == "__main__":
    common = shared_files()
    paper(ROOT, "intervals", common)
    paper(ROOT/"near", "near", common)
