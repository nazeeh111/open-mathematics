"""Build a separate copy of the label-field transfer over the constructible field.

OpenAI's original 4.34.1 source bundle is unchanged. This script applies
Sergi Galán's constructible-field changes, adapting import headers, and
puts the derived code in a disjoint namespace. See README.md for provenance.
"""
import gzip
from hashlib import sha256
import os
from pathlib import Path
import re
import subprocess
import sys
from zipfile import ZipFile

HERE = Path(__file__).resolve().parent
PATCH = '39d586ff0ab56cc7c4336ad0cbd88568067822118c3866438d39f59aed9483a1'
ARCHIVE = '2be41dac9bfb133b1374b3069cedff60acb92ce781d61bbf710e3447ef73bc8a'
ROOT = 'OAI.Geometry.PlaneColoring.BorelTransfer'
NOTICE = ('-- Adapted from OpenAI, family 158 (Apache 2.0), with the constructible-field\n'
          '-- patch by Sergi Galán (MIT). Namespace and module headers adapted here.\n')


def require(test, reason):
    if not test:
        raise ValueError(reason)


def read_changes():
    data = gzip.decompress((HERE / 'constructible.patch.gz').read_bytes())
    require(sha256(data).hexdigest() == PATCH, 'different constructible patch')
    changes = {}
    for part in data.decode().split('diff -ruN ')[1:]:
        header, *hunks = re.split(r'^@@ .*?@@.*?\n', part, flags=re.M)
        name = re.search(r'^\+\+\+ b/(.*)\.lean\t', header, re.M)[1].replace('/', '.')
        changes[name] = hunks
    require(len(changes) == 12, 'incomplete changes')
    return changes


def revise(text, hunks):
    # Two initial hunks were written before the upstream module conversion.
    old = 'module\n\npublic import Mathlib\n\n@[expose] public section\n'
    special = not text or hunks[0].startswith(' import Mathlib\n')
    if special and text:
        require(text.startswith(old), 'unexpected import header')
        text = 'import Mathlib\n' + text[len(old):]
    start = 0
    for hunk in hunks:
        rows = hunk.splitlines(keepends=True)
        require(all(s[0] in ' +-' for s in rows), 'malformed hunk')
        before = ''.join(s[1:] for s in rows if s[0] != '+')
        after = ''.join(s[1:] for s in rows if s[0] != '-')
        require((not before and not text) or (before and text.count(before, start) == 1),
                'missing or ambiguous patch context ' + before[:80])
        i = text.index(before, start)
        text = text[:i] + after + text[i+len(before):]
        start = i + len(after)
    if special:
        imports, tail = text.split('\n\n', 1)
        text = ('module\n\n' + imports.replace('import ', 'public import ') +
                '\n\n@[expose] public section\n\n' + tail)
    return text


def modules(bundle):
    require(sha256(bundle.read_bytes()).hexdigest() == ARCHIVE, 'different input archive')
    changes = read_changes()
    done = {}
    with ZipFile(bundle) as files:
        def visit(name):
            if name.replace('OAI.', 'CompassTransfer.') in done:
                return
            path = 'lean/' + name.replace('.', '/') + '.lean'
            text = '' if name == 'OAI.Analysis.PlaneSpectrum.Field' else files.read(path).decode()
            if name in changes:
                text = revise(text, changes.pop(name))
            for dep in re.findall(r'^(?:public )?import (OAI\.\S+)', text, re.M):
                visit(dep)
            require(text.startswith('module\n') and 'namespace OAI' in text, name)
            done[name.replace('OAI.', 'CompassTransfer.')] = NOTICE + re.sub(
                r'\bOAI\b', 'CompassTransfer', text)
        visit(ROOT)
    require(len(done) == 33 and not changes, 'unexpected dependency graph')
    return done


def build(output, sources):
    """Use an empty directory. Do not reuse stale compiled modules."""
    output.mkdir(parents=True, exist_ok=False)
    env = os.environ.copy()
    env['LEAN_PATH'] = str(output) + os.pathsep + env['LEAN_PATH']
    version = subprocess.check_output(['lean', '--version'], text=True)
    require('version 4.34.1,' in version, 'use the pinned toolchain')
    final = []
    for i, (name, text) in enumerate(sources.items(), 1):
        path = (output / name.replace('.', '/')).with_suffix('.lean')
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text)
        obj = path.with_suffix('.olean')
        print(i, '/', len(sources), name, flush=True)
        run = subprocess.run(['lean', '-j1', '-R', str(output), '-o', str(obj), str(path)],
                             env=env, text=True, stdout=subprocess.PIPE,
                             stderr=subprocess.STDOUT)
        print(run.stdout, end='', flush=True)
        run.check_returncode()
        if name in LOCAL:
            final.append(run.stdout)
    check_reports('\n'.join(final))


LOCAL = ['CompassClosure', 'CompassSixth', 'CompassDomain', 'CircleTransfer', 'CircleSeven']
THEOREMS = ['UnitCompass.finite_stage', 'UnitCompass.two_centres',
            'UnitCompass.eventual_obstruction', 'UnitCompass.sixth',
            'UnitCompass.domain_point', 'UnitCompass.eventual_of_domain',
            'FromCircles.constructible_law', 'FromCircles.from_no_law',
            'UnitCompass.eventually_seven']


def check_reports(text):
    for name in THEOREMS:
        pattern = r"'PlaneSix\." + re.escape(name) + r"' depends on axioms:\s*\[([^\]]*)\]"
        m = re.search(pattern, text)
        require(m is not None and {a.strip() for a in m[1].split(',')} <=
                {'propext', 'Classical.choice', 'Quot.sound'}, 'axioms of ' + name)
    print('Matched all nine axiom reports.')


def sources():
    base = HERE.parent
    result = modules(base / 'formal/family158.zip')
    result['FiniteWitness'] = (base / 'lean/FiniteWitness.lean').read_text()
    for name in LOCAL:
        result[name] = (HERE / (name+'.lean')).read_text()
    return result


if __name__ == '__main__':
    files = sources()
    if len(sys.argv) == 1:
        check_reports((HERE / 'verification.txt').read_text())
        print('Reconstructed', len(files), 'source modules. No compilation requested.')
    elif len(sys.argv) == 2:
        build(Path(sys.argv[1]).resolve(), files)
    else:
        raise SystemExit('usage: python3 -B transfer.py [FRESH_OUTPUT_DIRECTORY]')
