"""Check the direct finite-reduction application and its dependency reports.

Run after building Prophet58.MarginComplete. The --sources option only checks
the exact file inventory. Use make_margins.py to regenerate the data encoding
and the separate arithmetic programs to prove the local cost estimates.
"""
from hashlib import sha256
from pathlib import Path
from subprocess import run
import re
import sys

APPLICATION = 'ebde963422c3e44727e28280c8a75237fb2e9ba5417a20c4e741a5bb16b706fe'
SOURCES = 'feb7156a178f529f27ca4f09dc87a9447fab0700e68f1ad352aed73494536be6'
REQUIRED = {
    'Prophet58.Margin.direct_box',
    'Prophet58.Margin.direct_area',
    'Prophet58.Margin.direct_window',
    'Prophet58.Margin.direct_local',
    'Prophet58.Margin.direct_private',
    'Prophet58.Margin.number_of_pairs',
    'Prophet58.IID.restrict_weak',
    'Prophet58.IID.polynomial_reduction',
    'Prophet58.IID.strict_or_rejected',
    'Prophet58.IID.seeded_or_rejected',
}
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}


def names(data):
    command = r'^#print axioms (\S+)$'
    result = re.findall(command, data.decode(), re.M)
    if len(result) != 138 or len(set(result)) != 138 or not REQUIRED <= set(result):
        raise ValueError("missing or unexpected dependency request")
    if sha256(data).hexdigest() != APPLICATION:
        raise ValueError("application source mismatch")
    return result


def inventory(root):
    seen = set()
    pending = ['MarginComplete']
    while pending:
        name = pending.pop()
        if name in seen:
            continue
        seen.add(name)
        path = root / 'Prophet58' / (name + '.lean')
        pending.extend(re.findall(r'^import Prophet58\.(\w+)\s*$', path.read_text(), re.M))
    files = ['lean-toolchain', 'lakefile.toml', 'lake-manifest.json']
    files.extend('Prophet58/' + n + '.lean' for n in sorted(seen))
    entries = ''.join(sha256((root / f).read_bytes()).hexdigest() + '  ' + f + '\n'
                      for f in files)
    if len(seen) != 588 or sha256(entries.encode()).hexdigest() != SOURCES:
        raise ValueError('project source mismatch')
    return entries


def inspect(expected, output):
    if re.search('error:|warning:|sorryAx|native_decide|trustCompiler', output):
        raise ValueError('unexpected diagnostic or dependency')
    records = re.findall(r"^'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|"
                         r"does not depend on any axioms)$", output, re.M)
    if [k for k, _ in records] != expected:
        raise ValueError('dependency report mismatch')
    for name, axioms in records:
        if not set(axioms.replace(',', ' ').split()) <= ALLOWED:
            raise ValueError('unexpected axiom for ' + name)


def check(root, application, sources_only):
    requested = names(application.read_bytes())
    inventory(root)
    print("Matched application, 588 proof modules and project metadata", flush=True)
    if sources_only:
        return
    result = run(['lake', 'env', 'lean', '--version'], cwd=root, text=True,
                 capture_output=True, check=True)
    print(result.stdout.rstrip(), flush=True)
    if 'Lean (version 4.19.0,' not in result.stdout:
        raise ValueError('unexpected Lean version')
    result = run(['lake', 'env', 'lean', '-j1', str(application)], cwd=root,
                 text=True, capture_output=True)
    print(result.stdout)
    if result.stderr:
        print(result.stderr, file=sys.stderr)
    result.check_returncode()
    inspect(requested, result.stdout + result.stderr)
    print(f'Validated {len(requested)} axiom reports')


if __name__ == '__main__':
    if sys.argv[1:] not in ([], ['--sources']):
        raise SystemExit('Usage: python3 -I -B verify_margins.py [--sources]')
    home = Path(__file__).resolve().parent
    check(home, home / 'CheckMargins.lean', len(sys.argv) == 2)
