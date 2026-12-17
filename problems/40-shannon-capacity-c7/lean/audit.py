#!/usr/bin/env python3
"""Independently compare the Lean statement, numerical files and local build.

A consistency check on the build tree does not replace leanchecker.
For a new kernel check use build.py --replay with a fresh output directory.
"""
import argparse
import gzip
from hashlib import sha256
import json
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
DATA = HERE.parent / 'data'


def require(test, why):
    if not test:
        raise ValueError(why)


def load(path):
    raw = path.read_bytes()
    return json.loads(gzip.decompress(raw) if raw[:2] == b'\x1f\x8b' else raw)


def pin_counts(text):
    def nat(name):
        found = re.findall(r'^def ' + name + r' : Nat :=\s*([0-9]+)\s*$', text, re.M)
        require(len(found) == 1, name)
        return int(found[0])

    code = load(DATA / 'verified.json')
    m = nat('population')
    require(int(code['M']) == m and code['dimension'] == 700, 'population')
    require(code['lower'].replace('.', '') == str(nat('numerator')), 'decimal')
    a = nat('fineNumerator')
    require(a**700 < m * 10**25200 < (a+1)**700, 'fine decimal')
    for name, source in {
            'comparator': 'comparison.json', 'duCount': 'du.json', 'previous': 'first.json',
            'wholeComponents': 'preceding.json', 'rowCount': 'earlier.json.gz',
            'placementCount': 'placement.json.gz', 'initialCount': 'initial39.json.gz',
            'reportedKawane': 'reported-kawane.json'}.items():
        data = load(DATA / source)
        require(data['dimension'] == 700 and int(data['M']) == nat(name), source)

    competitors = (list(load(DATA / 'replays.json').values()) + load(DATA / 'truth.json')['codes']
                   + [load(DATA / 'du.json'), *load(DATA / 'wright.json').values()])
    matches = re.search(r'def replayedCounts : List Nat := \[([^\]]*)\]', text)
    require(matches is not None, 'missing public comparisons')
    vals = re.sub(r'--[^\n]*', '', matches[1]).replace('comparator', str(nat('comparator')))
    values = list(map(int, vals.replace('duCount', str(nat('duCount'))).split(',')))
    require(len(competitors) == 18 and values[-2] == nat("reportedKawane") and all(x['dimension'] == 700 for x in competitors)
            and values == [int(x['M']) for x in competitors], 'public comparisons')
    pairs = text.split('def sideProfiles :', 1)[1].split(']', 1)[0]
    short = [(int(d), int(k)) for d, k in re.findall(r'\((\d+), (\d+)\)', pairs)]
    wanted = [(int(name.split(',')[0])*5, value[0]) for name, value in code['side_counts'].items()]
    require(len(wanted)==12 and sorted(short) == sorted(wanted), 'short codes')
    require(all(m**e > k**700 for e, k in short), 'short-code powers')
    require(all(m**700 > k**700 for k in [*values, nat('reportedKawane')]), 'public powers')
    text = (HERE/'Layer.lean').read_text()
    direct, template = (load(DATA/name)['result'] for name in ('direct.json','templates.json'))
    require(direct['dimension'] == 350 and int(direct['M'])==nat('shortSize'), 'direct count')
    require(direct['lower'].replace('.','')==str(nat('shortNumerator')), 'direct interval')
    r=template['renewal']
    require(r['lower'].replace('.','')==str(nat('renewalNumerator')), 'root interval')
    require(int(r['numerator'])==nat('cut') and int(r['scale'])==10**30, 'finite cut')
    require((int(r['dimension']),int(r['L']),int(r['blocks']))==(10**33,10**32,2*10**32),
            'finite comparison parameters')
    coefficients = text.split('def coefficients : Histogram :=',1)[1].split(']',1)[0]
    entries=[v.strip() for v in coefficients.split('[',1)[1].split(',')]
    expected={int(k)//5:int(v) for k,v in r['coefficients'].items()}
    require(all(int(k)%5==0 and 0<=int(k)<350 for k in r['coefficients']), 'power indices')
    require(len(entries)==1+max(expected),'profile width')
    require([0 if v=='0' else nat(v) for v in entries]==
            [expected.get(i,0) for i in range(len(entries))], 'coefficient drift')
    require(nat('shortSize')**700>m**350, 'direct improvement')
    require(nat('cut')**350>nat('shortSize')*10**10500, 'growth improvement')
    text = (HERE/'Interior.lean').read_text()
    data = load(DATA/'interior.json')['result']
    require(int(data['lower'].replace('.','')) == nat('numerator') and
            int(data['numerator']) == nat('comparison'), 'internal template bound')
    coef = {int(h)//5:int(c) for h,c in data['coefficients'].items()}
    require(all(int(h)%5==0 and 0<=int(h)<350 for h in data['coefficients']), 'indices')
    values = list(map(int,text.split('def layers : Histogram := [',1)[1].split(']',1)[0].split(',')))
    require(values==[coef.get(i,0) for i in range(1+max(coef))], 'internal histogram')
    require(int(data['scale'])==10**30 and int(data['blocks'])==2*10**32
            and int(data['dimension'])==10**33, 'internal witness')
    print('Matched the internal template family and all',len(coef),'nonzero coefficients.')
    text = (HERE/'Forest.lean').read_text()
    data = load(DATA/'forest.json')['result']
    require(int(data['lower'].replace('.','')) == nat('numerator') and
            int(data['numerator']) == nat('comparison'), 'split template bound')
    coef = {int(h)//5:int(c) for h,c in data['coefficients'].items()}
    require(all(int(h)%5==0 and 0<=int(h)<350 for h in data['coefficients']), 'indices')
    values = list(map(int,text.split('def layers : Histogram := [',1)[1].split(']',1)[0].split(',')))
    require(values==[coef.get(i,0) for i in range(1+max(coef))], 'split histogram')
    require(int(data['scale'])==10**30 and int(data['blocks'])==2*10**32
            and int(data['dimension'])==10**33, 'split witness')
    print('Matched the split template family and all',len(coef),'nonzero coefficients.')
    print('Matched 18 public counts, the Kawane ledger entry, 12 physical profiles,')
    print('both template targets, all recurrence coefficients and finite test parameters.')


def hash_file(path):
    return sha256(path.read_bytes()).hexdigest()


def check_build(out, report, pinned):
    top = report['target']
    checked = load(out / 'checked.json')
    version = report['toolchain']
    require('version '+(HERE/'lean-toolchain').read_text().split(':v')[-1].strip()+',' in version,
            'toolchain')
    seen = {}

    def visit(name):
        if name in seen:
            return seen[name]
        require(re.fullmatch(r'[A-Za-z0-9_]+', name), 'invalid module name')
        path = out / (name + '.lean')
        material = path.read_text()
        if pinned==HERE/'Acceptance.lean' and (HERE/path.name).is_file():
            require(path.read_bytes()==(HERE/path.name).read_bytes(),name+' current source')
        require(not re.search(r'\b(sorry|admit|axiom|sorryAx|native_decide|unsafe|run_tac|extern)\b',
                              material), name + ' unsupported declaration')
        deps = []
        for line in material.splitlines():
            words = line.split()
            if words and words[0] == 'import':
                require(len(words) == 2, name + ' import')
                if words[1] != 'Std':
                    deps.append(visit(words[1]))
        key = sha256(json.dumps([version, material, *deps]).encode()).hexdigest()
        record = checked[name]
        require(record['src'] == key and record.get('replay') is True, name + ' build mark')
        require(record['obj'] == hash_file(out / (name + '.olean')), name + ' object')
        reply = (out / (name + '.replay.log')).read_text().splitlines()
        require('replaying ' + name in reply, name + ' replay')
        build = (out / (name + '.build.log')).read_text()
        require(not re.search(r'\b(error|warning):', build + '\n' + '\n'.join(reply)), name + ' log')
        seen[name] = key
        return key

    require(visit(top) == report['source_root'], 'transitive source digest')
    require(report['modules'] == len(seen) == report['kernel_replays'], 'module count')
    require(hash_file(out / (top + '.lean')) == report['target_sha256'] == hash_file(pinned),
            'public target source')
    entries = re.findall(r'^#print axioms C7\.([\w.]+)$', pinned.read_text(), re.M)
    axioms = {}
    for reply in (out / (top + '.build.log')).read_text().splitlines():
        item = re.fullmatch(r"'C7\.([\w.]+)' (?:does not depend on any axioms|"
                            r"depends on axioms: \[([^\]]*)\])", reply)
        if item:
            name, deps = item.groups()
            require(name not in axioms, 'repeated audit ' + name)
            axioms[name] = sorted(deps.split(', ')) if deps else []
            require(set(axioms[name]) <= {'Classical.choice','Quot.sound','propext'}, name)
    require(sorted(entries) == sorted(axioms) and axioms == report['axioms'] and entries,
            'independent axiom audit')
    print('Verified', len(seen), 'source and object digests, replay logs and', len(entries),
          'axiom lists for', top)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('out', nargs='?', type=Path, help='full build with --replay')
    args = parser.parse_args()
    pin_counts((HERE / 'Acceptance.lean').read_text())
    if args.out:
        result = load(args.out / 'proof-report.json')
        require(result['target'] == 'Acceptance', 'use the full build')
        check_build(args.out, result, HERE / 'Acceptance.lean')
