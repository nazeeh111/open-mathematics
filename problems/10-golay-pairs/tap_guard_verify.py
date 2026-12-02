"""Recheck each guard record on its claimed coefficient rows, then its area.

Input is one JSON object per line, with fields vertices (homogeneous
r,t,d triples), radius, case, rows (triples), orbit and guards. This
checks modular sign consistency by a fresh SAT run and Python LRAT
unit-propagation replay on the selected rows only. Geometry is checked by
an independent exact vertical sweep, including missing segments and points.
"""
from argparse import ArgumentParser
from collections import defaultdict
import json
from pathlib import Path
from tap_guard_coverage import coverage
from tap_prefix_lrat import conditions, core_orbit, solve_core
from tap_prefix_sat import CASES, build_rows, cadical


def verify_row(rec, solver):
    case=tuple(rec["case"])
    if case not in CASES:
        raise ValueError("unrecognized coefficient case")
    offsets=list(map(tuple,rec["rows"]))
    r=rec["radius"]
    if any(len(off)!=3 or any(type(v) is not int or abs(v)>r for v in off) for off in offsets):
        raise ValueError("row outside stated coefficient cube")
    vertices=tuple(map(tuple,rec["vertices"]))
    if any(len(v)!=3 or any(type(c) is not int for c in v) for v in vertices):
        raise ValueError("invalid homogeneous vertex")
    sys=build_rows(offsets,vertices)
    if len(sys.rows)!=len(set(offsets)) or set(sys.offsets)!=set(offsets):
        raise ValueError("duplicate, negative or aliased coefficient rows")
    ids=tuple(range(len(sys.rows)))
    guards=tuple((tuple(f),s) for f,s in rec["guards"])
    orbit=tuple(sorted(map(tuple,rec["orbit"])))
    if guards!=conditions(sys,ids):
        raise ValueError("recorded guards disagree with the coefficient rows")
    if not orbit or not set(orbit)<=set(core_orbit(sys,ids,case)):
        raise ValueError("uncertified sign orbit")
    status,_=solve_core(sys,case,solver)
    if status!="UNSAT":
        raise ValueError("recorded coefficient rows admit a sign model")
    return orbit,guards


def verify(records,solver):
    grouped=defaultdict(list)
    all_guards=[]
    for index,rec in enumerate(records):
        orbit,guards=verify_row(rec,solver)
        all_guards.append(guards)
        for case in orbit:
            grouped[case].append(index)
    by_ids=defaultdict(list)
    for case in CASES:
        by_ids[tuple(grouped[case])].append(case)
    return [{"cases":cases,**coverage([all_guards[i] for i in ids])}
            for ids,cases in by_ids.items()]


if __name__=="__main__":
    cli=ArgumentParser(description=__doc__)
    cli.add_argument("file",type=Path)
    cli.add_argument("--solver",type=Path)
    args=cli.parse_args()
    with args.file.open() as f:
        recs=[json.loads(line) for line in f if line.strip()]
    print(json.dumps({"records":len(recs),"regions":verify(recs,args.solver or cadical())},
                     default=str,sort_keys=True))
