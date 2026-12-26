"""Test the standalone application checks before invoking Lean.

Run this on the repository copy. The test supplies in-memory variants
of Check.lean to the source checks in the actual verification script.
It never writes over the application.
"""
from pathlib import Path
from hashlib import sha256
import re
from unittest.mock import patch


def check(v, s, msg=None):
    with patch.object(Path, 'read_bytes', return_value=s), \
            patch.object(Path, 'read_text', return_value=s.decode('utf-8')):
        try:
            exec(v, {})
        except SystemExit as error:
            if msg is None or str(error) != msg:
                raise
        else:
            if msg is not None:
                raise ArithmeticError('altered application accepted')


def run(anc):
    original = (anc/'Check.lean').read_bytes()
    module = (anc/'verify.sh').read_text()
    code = module.split("python3 -I -B - <<'PY'\n")[-1].split('proc = run(')[0]
    if '# Required application theorems' not in code:
        raise ValueError('source check not found')
    names = re.findall(r'^#print axioms (\S+)', original.decode(), re.M)
    print('Reports', len(names), 'pinned source', sha256(original).hexdigest())
    check(code, original)
    required = [t for t in names if t.startswith('Prophet58.Dilation.direct_')]
    if len(required) != 9:
        raise ValueError('expected nine applications')
    for name in required:
        line = ('#print axioms '+name+'\n').encode()
        msg = 'missing required application or unexpected report count'
        check(code, original.replace(line, b''), msg)
        check(code, original.replace(line, b'#print axioms Prophet58.Dilation.unexpected\n'), msg)
        print('Rejected omission and substitution of', name)
    check(code, original+b'\n', 'direct application has changed')
    print('Rejected changed application with all report names preserved')


if __name__ == '__main__':
    run(Path(__file__).resolve().parent.parent/'anc')
