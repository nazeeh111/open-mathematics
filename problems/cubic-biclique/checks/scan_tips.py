#!/usr/bin/env python3
"""Search frozen branch tips by content. No checkout, fetch or archive expansion.

Pass a local clone containing the specified commits and trees. Poppler's
pdftotext is used for PDFs. The optional SQLite cache stores counts only.
"""
from argparse import ArgumentParser
from collections import Counter, defaultdict
from hashlib import sha256
from pathlib import Path
import os
import re
import sqlite3
import subprocess

TIPS = Path(__file__).with_name("branch-tips.txt")
LIMIT = 3_500_000
SUFFIXES = tuple("." + x for x in (
    "md txt markdown tex lean bib rst py html yaml toml ipynb org typ mmd adoc csv json "
    "jl sage cc cpp c hs rs wl sagemath").split())
COMMON = (rb"biclique|reverse.?sidorenko|1809\.09462|2506\.13659|2610\.00241|"
          rb"homomorphism.{0,40}(inequal|maximi|regular)|partition.function.{0,60}(graph|spin)|"
          rb"bipartite.double.cover|one.positive.eigenvalue|spin.model")
TEXT = re.compile(COMMON + rb"|antiferro|sah.{0,48}(stoner|sawhney.{0,20}zhao)|"
                  rb"K_?\{?3,\s*3\}?.{0,40}(graph|hom|partition)", re.I)
PDF = re.compile(COMMON + rb"|anti[ -]?ferroma|Sah.{0,48}(stoner|zhao)", re.I)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=Path.cwd())
    parser.add_argument("--tips", type=Path, default=TIPS)
    parser.add_argument("--cache", help="new or existing project-specific SQLite cache")
    parser.add_argument("--pdftotext", default="pdftotext")
    args = parser.parse_args()
    env = dict(os.environ, GIT_NO_LAZY_FETCH="1", GIT_ALLOW_PROTOCOL="")
    git = ["git", "-C", str(args.repo), "-c", "protocol.allow=never"]
    paths = defaultdict(set)
    tips = [s.split()[0] for s in args.tips.read_text().splitlines() if s.strip()]
    for commit in tips:
        if not re.fullmatch("[a-f0-9]{40}", commit):
            raise ValueError("Expected a table of SHA-1 commit IDs and branch names")
        tree = subprocess.check_output([*git, "ls-tree", "--full-tree", "-r", "-z", commit], env=env)
        for line in tree.split(b"\0"):
            if not line:
                continue
            meta, path = line.split(b"\t", 1)
            _, kind, oid = meta.split()
            if kind == b"blob":
                paths[oid].add(path.decode(errors="replace"))

    print(f"tips={len(tips)} distinct_blobs={len(paths)}", flush=True)
    records = subprocess.check_output([*git, "cat-file", "--batch-check"],
        env=env, input=b"".join(oid+b"\n" for oid in sorted(paths))).splitlines()
    if len(records) != len(paths):
        raise RuntimeError("Git omitted requested metadata")
    pdftotext = [args.pdftotext]
    version = subprocess.check_output(pdftotext+["-v"], stderr=subprocess.STDOUT)
    key = sha256(TEXT.pattern+PDF.pattern+version+b"pdf-whitespace-v1").hexdigest()
    db = sqlite3.connect(args.cache or ":memory:")
    db.execute("CREATE TABLE IF NOT EXISTS scan "
               "(method TEXT, kind TEXT, oid TEXT, hits INTEGER, PRIMARY KEY(method,kind,oid))")
    counts = Counter()
    errors = []
    with subprocess.Popen([*git,"cat-file","--batch"], env=env,
                          stdin=subprocess.PIPE,stdout=subprocess.PIPE) as proc:
        for record in records:
            oid, kind, *size = record.split()
            names = sorted(paths[oid])
            label = oid.decode()
            for name in names:
                if TEXT.search(name.encode()):
                    print("PATH",label,name)
            if kind == b"missing" or int(size[0]) >= LIMIT:
                counts["missing_or_large"] += 1
                continue
            pdf = any(p.lower().endswith(".pdf") for p in names)
            if not pdf and not any(p.lower().endswith(SUFFIXES) for p in names):
                counts["other"] += 1
                continue
            mode = "pdf" if pdf else "text"
            counts[mode] += 1
            cached = db.execute("SELECT hits FROM scan WHERE method=? AND kind=? AND oid=?",
                                (key,mode,label)).fetchone()
            if cached:
                hits, = cached
            else:
                proc.stdin.write(oid+b"\n")
                proc.stdin.flush()
                if proc.stdout.readline().rstrip() != record:
                    raise RuntimeError(f"Git header mismatch at {label}")
                data = proc.stdout.read(int(size[0]))
                if len(data) != int(size[0]) or proc.stdout.read(1) != b"\n":
                    raise RuntimeError(f"Truncated blob {label}")
                if pdf:
                    result = subprocess.run(pdftotext+["-","-"],input=data,capture_output=True)
                    if result.returncode:
                        errors.append((label,names[0]))
                        continue
                    data = b" ".join(result.stdout.split())
                hits = sum(1 for _ in (PDF if pdf else TEXT).finditer(data))
                db.execute("INSERT INTO scan VALUES (?,?,?,?)",(key,mode,label,hits))
                if pdf or counts["text"] % 200 == 0:
                    db.commit()
            if hits:
                print("HIT",mode,label,hits,names[0],flush=True)
                counts[mode+"_matched"] += 1
        proc.stdin.close()
        if proc.wait():
            raise RuntimeError("Git object reader failed")
    db.commit()
    db.close()
    for category in ["text","pdf","missing_or_large","other","text_matched","pdf_matched"]:
        print(category,counts[category])
    if errors:
        raise RuntimeError(f"PDF extraction failures: {errors}")


if __name__ == "__main__":
    main()
