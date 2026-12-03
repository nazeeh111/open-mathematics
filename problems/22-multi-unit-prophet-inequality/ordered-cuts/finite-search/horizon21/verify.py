"""Exact short-policy and longer-law comparison at 21 draws."""
import gzip
import json
from pathlib import Path
from runpy import run_path

HERE=Path(__file__).resolve().parent
search=run_path(str(HERE.parent/"search.py"))
transfer=run_path(str(HERE.parents[2]/"extremal/beta-potentials/horizon17/low/verify.py"))

def gap(record):
    return transfer["short_lower"](record,search)-transfer["long_upper"](record,search["benchmark"])

def records():
    with gzip.open(HERE.parent/"through20/certificates.json.gz","rt") as src:
        out={r["k"]:r for r in json.load(src) if r["n"]==21}
    assert sorted(out)==list(range(2,17))
    return out

if __name__=="__main__":
    if not __debug__: raise SystemExit("Run without -O.")
    cases=records()
    with gzip.open(HERE/"supplement.json.gz","rt") as src:
        for r in json.load(src):
            assert r["n"]==21
            cases[r["k"]]=r
    assert sorted(cases)==list(range(2,18))
    for k,rec in sorted(cases.items()):
        value=gap(rec)
        assert value>0,k
        print(k,search["decimal_outward"](value,12))
