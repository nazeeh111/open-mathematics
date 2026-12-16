"""Construct the assembly proof from the list of rejection and
selection budgets. The Lean kernel checks prices, margins and coverage.
"""
from collections import defaultdict
from pathlib import Path
from runpy import run_path
import sys

base = Path(__file__).resolve().parent
methods = run_path(str(base/'generate.py'))


def render():
    entries = methods['from_plan']()
    modules = list(methods['render']())
    imports = ''.join(f'import Prophet58.{name}\n' for name, _ in modules)
    costs = methods['floor']
    cases = defaultdict(list)
    for i, (M, k, j, R, a, q) in enumerate(entries):
        if M >= 4:
            cases[M].append(
                f'  (span {M} {k} {j} (q := {q}) (c := {costs(M,k)}) grid{i:03} (by decide +kernel))')
    body = imports+'import Prophet58.AffineSpan\n\n'
    body += '''namespace Prophet58.Affine.Grid

set_option maxHeartbeats 10000000
set_option maxRecDepth 8192

'''
    for M, steps in cases.items():
        body += f'theorem cover{M:02} : Span {M} 4 0 :=\n'
        expr = steps.pop().strip()
        for level, call in enumerate(reversed(steps)):
            expr = 'join '+call.strip()+'\n'+('  '*(len(steps)-level+1))+'('+expr+')'
        body += '  '+expr+'\n\n'
    body += '''theorem cover_all (M : ℕ) (hl : 4 ≤ M) (hu : M ≤ 12) : Span M 4 0 := by
  have h : M=4 ∨ M=5 ∨ M=6 ∨ M=7 ∨ M=8 ∨ M=9 ∨ M=10 ∨ M=11 ∨ M=12 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
'''
    body += ''.join(f'  · exact cover{M:02}\n' for M in range(4, 13))
    return body+'\nend Prophet58.Affine.Grid\n'


if __name__ == '__main__':
    sys.stdout.write(render())
