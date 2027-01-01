"""Keep only the RUP clauses needed for the final contradiction.

Input is the text LRAT output from ribbon_check.py --keep DIR.
The input must have been checked before pruning. The resulting certificate
is checked independently by both verify_ribbon.py and rup.cpp.
"""
import argparse
import hashlib
import json
from pathlib import Path
import zipfile

HERE = Path(__file__).resolve().parent


def records():
    return [json.loads(x) for x in (HERE/'runs.jsonl').read_text().splitlines()]


def prune(path, clauses, additions):
    # Retain original clause numbers. Only new clauses require renumbering.
    rows = {}
    empty = None
    with path.open('rb') as f:
        for line in f:
            a, rest = line.split(b' ', 1)
            if rest.startswith(b'd '):
                continue
            i = int(a)
            if i != clauses+len(rows)+1:
                raise ValueError('nonconsecutive addition')
            rows[i] = rest
            if rest.startswith(b'0 '):
                empty = i
    if not empty or len(rows) != additions:
        raise ValueError('incomplete derivation')
    keep = {empty}
    for i in range(empty, clauses, -1):
        if i not in keep:
            continue
        line = list(map(int, rows[i].split()))
        p = line.index(0)
        if line[-1] or not all(0 < j < i for j in line[p+1:-1]):
            raise ValueError('not a RUP trace')
        keep.update(j for j in line[p+1:-1] if j>clauses)
    rename = {v:i for i,v in enumerate(sorted(keep),clauses+1)}
    out = bytearray()
    count = 0
    for i, label in rename.items():
        line = list(map(int, rows[i].split()))
        p = line.index(0)
        hints = [rename.get(j,j) for j in line[p+1:-1]]
        count += len(hints)
        out += (' '.join(map(str,[label,*line[:p],0,*hints,0]))+'\n').encode()
    return bytes(out), len(rename), count


def main(folder, output):
    runs = records()
    if len(runs) != 29:
        raise ValueError('bad number of cases')
    with zipfile.ZipFile(output,'x') as archive:
        for r in runs:
            name = r['case']
            if hashlib.sha256((folder/(name+'.cnf')).read_bytes()).hexdigest()!=r['sha256']:
                raise ValueError(name+' has a different CNF')
            data, n, count = prune(folder/(name+'.lrat'),r['clauses'],r['additions'])
            entry=zipfile.ZipInfo(name+'.lrat',(2027,1,1,0,0,0))
            entry.external_attr=0o100644<<16
            entry.create_system=3
            archive.writestr(entry,data,compress_type=zipfile.ZIP_DEFLATED,compresslevel=9)
            print(name, n, count, len(data), flush=True)


if __name__ == '__main__':
    a = argparse.ArgumentParser(description=__doc__)
    a.add_argument('folder',type=Path)
    a.add_argument('output',type=Path)
    options=a.parse_args()
    main(options.folder,options.output)
