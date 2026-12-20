"""Rebuild the unbranded arXiv archive, including ancillary verifiers."""
from pathlib import Path
from hashlib import sha256
from zipfile import ZipFile, ZipInfo, ZIP_DEFLATED
import re

root = Path(__file__).resolve().parent
archive = root / "rational-arxiv.zip"
files = {"anc/README.txt": (root/"ancillary.txt").read_bytes()}
queue = ["rational.tex"]
while queue:
    name = queue.pop()
    assert name not in files, name
    files[name] = (root/name).read_bytes()
    queue.extend(x+".tex" for x in re.findall(r"\\input\{(\w+)\}", files[name].decode()))
assert set(f.name for f in root.glob("*.tex")) == {f for f in files if f.endswith(".tex")}

for name in ("Balance", "Equality", "Fold", "WilliamsGrid", "Compression", "Williams", "Ranks",
             "LeastResidue", "Block", "Potential", "Counting", "PrimeTable"):
    files["anc/lean/"+name+".lean"] = (root.parent/"lean"/(name+".lean")).read_bytes()
for name in ("BaseFormula", "RankChange", "RatioLayout", "SignCost"):
    files["anc/smoothing/lean/"+name+".lean"] = (root.parent/"smoothing"/"lean"/(name+".lean")).read_bytes()
for folder, pattern in (("lean", "*.lean"), ("checks", "*.py")):
    for f in (root/folder).glob(pattern):
        files["anc/rational/"+folder+"/"+f.name] = f.read_bytes()
for name in ("lake-manifest.json", "lakefile.toml", "lean-toolchain"):
    files["anc/rational/lean/"+name] = (root/"lean"/name).read_bytes()

with ZipFile(archive, "w") as z:
    for name, data in sorted(files.items()):
        info = ZipInfo(name, (2026, 12, 19, 0, 0, 0))
        info.create_system = 3
        info.external_attr = 0o100644 << 16
        z.writestr(info, data, compress_type=ZIP_DEFLATED)
with ZipFile(archive) as z:
    assert z.testzip() is None
    assert z.namelist() == sorted(files)
    assert all(z.read(f) == data for f, data in files.items())
print(archive.name, len(files), "files", sha256(archive.read_bytes()).hexdigest())
