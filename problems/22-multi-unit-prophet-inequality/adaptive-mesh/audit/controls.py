"""Exercise both the inventory and the standalone application checks."""

from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch
import os
import re
import tarfile
from contextlib import redirect_stdout
from io import StringIO


def test(code, message=None, scope=None):
    try:
        exec(code, {} if scope is None else scope)
    except SystemExit as err:
        if message is None or not str(err).startswith(message):
            raise
    else:
        if message is not None:
            raise ArithmeticError('changed input accepted')


def check_archive(archive):
    with TemporaryDirectory() as d, tarfile.open(archive, 'r:gz') as tar:
        # Examine in memory. An archive member never chooses an output path.
        members = {p.name: tar.extractfile(p).read() for p in tar if p.isfile()}
        if len(members) != 750 or tar.getnames() != sorted(members):
            raise ValueError("unexpected archive contents")
        with_dir = Path(d)
        for name, content in members.items():
            if not re.fullmatch(r'[A-Za-z0-9_./-]+', name) or '..' in name or name.startswith('/'):
                raise ValueError("unexpected name")
            dst = with_dir/name
            dst.parent.mkdir(exist_ok=True, parents=True)
            dst.write_bytes(content)
        old = Path.cwd()
        try:
            os.chdir(with_dir/'anc')
            script = Path("verify.sh").read_text()
            code = script.split("python3 -I -B - <<'PY'\n")[1].split("\nPY\n")[0]
            test(code)
            for file in ("Lag/Curve.lean", "lean/Prophet58/BoundarySeparator.lean",
                         "Check.lean", "intervals.py", "bounds.txt", "example.py"):
                src = Path(file)
                raw = src.read_bytes()
                src.write_bytes(raw+b'\n')
                test(code, "standalone source or version mismatch")
                src.write_bytes(raw)
            test(code)
            print("Rejected six one-byte changes in the archive")
        finally:
            os.chdir(old)


def application(root):
    script = (root/"anc/verify.sh").read_text()
    pre = script.split("lake env python3 -I -B - <<'PY'\n")[1].split("\ndef compile_source(")[0]
    original = (root/"anc/Check.lean").read_bytes()
    names = re.findall(r'^#print axioms (Prophet58\.Lag\.Audit\.\S+)', original.decode(), re.M)
    if len(names) != 6 or sha256(original).hexdigest() not in pre:
        raise ValueError("application inputs")

    def verify(data, message=None):
        with patch.object(Path, "read_bytes", return_value=data), \
             patch.object(Path, "read_text", return_value=data.decode()):
            test(pre, message)

    verify(original)
    for name in names:
        line = ("#print axioms "+name+"\n").encode()
        for change in (b"", b"#print axioms Prophet58.Lag.Audit.invalid\n"):
            verify(original.replace(line, change), "missing required application or unexpected report count")
        print("Rejected omission and substitution of", name)
    verify(original+b"\n", "direct application has changed")
    print("Rejected changed application with names preserved")


def reports(root):
    """Exercise the actual output parser on mutations of a valid report."""
    script = (root/"anc/verify.sh").read_text()
    code = "found = "+script.split("\nfound = ")[1].split("\nPY\n")[0]
    source = (root/"anc/Check.lean").read_text()
    names = re.findall(r'^#print axioms (\S+)', source, re.M)
    if len(names) != 125 or len(set(names)) != 125:
        raise ValueError("reports inventory")
    log = root/"verified/lean.txt"
    text = log.read_text() if log.exists() else (root/"test/lean.log").read_text()
    matches = list(re.finditer(r"'[^']+' (?:depends on axioms:\s*\[[^\]]*\]|"
                               r"does not depend on any axioms)", text))
    if len(matches) != len(names) or text.count("Validated 125 axiom reports") != 1:
        raise ValueError("expected the recorded application")
    lines = [s.group(0) for s in matches]

    def verify(items, message=None):
        with redirect_stdout(StringIO()) as out:
            test(code, message, {"names": names, "reports": "\n".join(items), "re": re})
        if message is None and out.getvalue() != "Validated 125 axiom reports\n":
            raise ValueError("unrecognized report count")

    verify(lines)
    bad = "missing or unexpected axiom report"
    i = names.index("Prophet58.Lag.Audit.randomized")
    without = lines[:i]+lines[i+1:]
    verify(without, bad)
    verify(lines+[lines[i]], bad)
    verify(lines[:i]+[lines[i+1],lines[i]]+lines[i+2:], bad)
    verify(lines[:i]+[lines[i-1]]+lines[i+1:], bad)
    verify(lines[:i]+[lines[i].replace(names[i], "another.name")]+lines[i+1:], bad)
    for value in ("sorryAx", "report.Custom", "Lean.ofReduceBool"):
        line = f"'{names[i]}' depends on axioms: [propext, {value}]"
        verify(lines[:i]+[line]+lines[i+1:], names[i]+" uses unexpected axioms")
    # A smaller set of allowed axioms remains valid, even if the text changes.
    verify(lines[:i]+[f"'{names[i]}' depends on axioms: [propext]"]+lines[i+1:])
    print("Rejected five name or order changes and three disallowed axioms")
    print("Accepted a subset of the allowed axioms")


if __name__ == "__main__":
    root = Path(__file__).resolve().parent.parent
    application(root)
    reports(root)
    check_archive((root/"arxiv.tar.gz") if (root/"arxiv.tar.gz").exists()
                  else root/"paper/arxiv.tar.gz")
