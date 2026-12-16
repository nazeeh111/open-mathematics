"""Check the joint dependency set of the declarations in Acceptance.lean.

Run after building the library. The standard replay in verify.sh also prints
each individual result. This additional check visits shared proofs only once.
"""
from pathlib import Path
from subprocess import run
import json
import re
import sys

PROGRAM = """
open Lean Elab Command
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/- Computes a union over a fixed list using the traversal that backs #print axioms. -/
run_cmd do
  let env ← getEnv
  let names := @@names@@
  let mut state : CollectAxioms.State := {}
  for name in names do
    let c := name.toName
    unless (env.checked.get.find? c).isSome do
      throwError "missing declaration {c}"
    state := (((CollectAxioms.collect c).run env).run state).2
  for ax in state.axioms do
    unless [`propext, `Classical.choice, `Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
  logInfo m!"Kernel traversal of {names.length} declarations gives {state.axioms}"

"""


def source(code):
    head, cut, tail = code.partition('#print axioms ')
    if cut == '' or not head.startswith('import Prophet58\n'):
        raise ValueError('missing project import or dependency list')
    names = []
    for line in (cut+tail).splitlines():
        if not line.strip():
            continue
        m = re.fullmatch(r'#print axioms (Prophet58\.[\w.\x27]+)', line)
        if not m:
            raise ValueError('unexpected command among dependency reports '+line)
        names.append(m[1])
    if len(names) != len(set(names)):
        raise ValueError('duplicate declaration')
    head = head.replace('import Prophet58\n', 'import Prophet58\nimport Lean.Util.CollectAxioms\n', 1)
    return head + PROGRAM.replace('@@names@@', json.dumps(names, ensure_ascii=False)), names


def main(root):
    code, names = source((root/'Acceptance.lean').read_text(encoding='utf-8'))
    result = run(['lake', 'env', 'lean', '-j1', '--stdin'], cwd=root,
                 text=True, input=code, capture_output=True)
    print(result.stdout.rstrip())
    if result.stderr:
        print(result.stderr, file=sys.stderr)
    result.check_returncode()
    if re.search(r'(?:warning|error):|sorryAx|native_decide', result.stdout+result.stderr):
        raise ArithmeticError('unexpected diagnostic')
    pattern = rf'^Kernel traversal of {len(names)} declarations gives \[([^\]]*)\]$'
    reports = re.findall(pattern, result.stdout, re.MULTILINE)
    if len(reports) != 1 or set(reports[0].split(', ')) != {'propext', 'Classical.choice', 'Quot.sound'}:
        raise ArithmeticError('unexpected joint dependency result')
    print('Verified joint dependencies for', len(names), 'declarations')


if __name__ == '__main__':
    main(Path(__file__).resolve().parent)
