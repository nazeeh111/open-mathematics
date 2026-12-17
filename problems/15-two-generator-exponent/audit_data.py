#!/usr/bin/env python3
"""Run the independent arithmetic checks and corrupt-input controls.

Use Python 3.10+ and a C++17 compiler. This program never supplies
data to Lean or writes in the proof directory.
"""
from pathlib import Path
import os
import subprocess
import sys
import tempfile


ROOT = Path(__file__).resolve().parent
PAPER = ROOT / 'paper.tex'


def run(*command):
    return subprocess.run(command, cwd=ROOT, check=True, text=True,
                          stdout=subprocess.PIPE).stdout


def main():
    tex = PAPER.read_text(encoding='utf-8')
    table = tex.split(r'\begin{verbatim}')[1].split(r'\end{verbatim}')[0].strip()
    found = run(sys.executable, '-B', 'search_coefficients.py').strip()
    if found != table:
        raise ValueError('the search did not recover the manuscript table')
    print('Recovered all 12 rows by elimination.', flush=True)
    print(run(sys.executable, '-B', 'rebuild_certificate.py', 'paper.tex',
              '--check', 'lean').strip(), flush=True)
    # Some build sandboxes forbid removing even an empty directory.
    # Only temporary-file cleanup is optional. Every check below is mandatory.
    with tempfile.TemporaryDirectory(prefix='exponent-240-', ignore_cleanup_errors=True) as td:
        directory = Path(td)
        verifier = directory / 'verify'
        run(os.environ.get('CXX', 'c++'), '-std=c++17', '-O2', '-Wall', '-Wextra',
            '-pedantic', 'verify.cpp', '-o', verifier)
        print(run(verifier, PAPER).strip(), flush=True)
        rows = table.splitlines()
        controls = []
        for bit in (0, 28, 102):
            index, left, right = rows[0].split()
            flipped = f'{index} {int(left,16) ^ (1 << bit):026x} {right}'
            controls.append((f'row {index}, bit {bit}', [flipped] + rows[1:],
                             'gradient mismatch'))
        controls.append(('missing first row', rows[1:], 'incomplete table'))
        for change, changed, error in controls:
            test = directory / 'changed.tex'
            test.write_text(tex.replace(table, '\n'.join(changed)), encoding='utf-8')
            proc = subprocess.run([verifier, test], capture_output=True, text=True)
            if proc.returncode != 1 or error not in proc.stderr:
                raise ValueError(f'wrong response to {change} ({proc})')
            print(f'Rejected {change} ({proc.stderr.strip()}).', flush=True)


if __name__ == '__main__':
    main()
