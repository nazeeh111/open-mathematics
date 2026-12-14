"""Emit the 32 even-half contradiction sums as a Lean kernel check."""
from hashlib import sha256
from pathlib import Path
import json
import argparse
from even import system, OFFSETS, EXCEPTION, sites, add_rows
from certify import array, explain

if not __debug__:
    raise RuntimeError("use Python with assertions enabled")


def selections():
    for r in range(2,32):
        if r!=6:
            rows=system(r,1)[:5*r+3]
            yield r,1,list(sites(explain(rows,[1])[0]))
    yield 6,3,list(EXCEPTION)
    for r in (32,33):
        yield r,1,[i*r+h for i,S in enumerate(OFFSETS[r%2]) for h in S]


def module():
    lines=['import Transfer','open MoveTransfer','namespace EvenChanges',
           'set_option Elab.async false','set_option maxHeartbeats 0',
           'set_option maxRecDepth 30000','']
    names=[]
    indices={}
    for r,m,sel in selections():
        rows=system(r,m)
        terms=[rows[i] for i in sel]
        assert len(terms)==len(set(sel))>0 and add_rows(terms)==1
        name=f'rows_{r}_{m}'
        names.append(name)
        indices[name]=sel
        lines.extend([f'def {name} : List Nat := {array(terms)}',''])
    assert len(names)==len(set(names))==32
    lines.extend(['def allCases : List (List Nat) := [',
                  '    '+',\n    '.join(', '.join(names[i:i+4]) for i in range(0,32,4))+']','',
                  'def fails (rs : List Nat) : Bool :=',
                  '  decide (combination rs ((1 <<< rs.length)-1) = 1)','',
                  'theorem certificate : allCases.length=32 ∧ allCases.all fails=true := by',
                  '  decide +kernel','',
                  'theorem excluded (rs : List Nat) (h : rs ∈ allCases) (a : Assignment) :',
                  '    ¬ Satisfies a rs := by',
                  '  intro valid',
                  '  have bad := List.all_eq_true.mp certificate.2 rs h',
                  '  unfold fails at bad',
                  '  have eq := of_decide_eq_true bad',
                  '  have ok := combination_ok valid ((1 <<< rs.length)-1)',
                  '  rw [eq,a.const] at ok',
                  '  contradiction','',
                  '#print axioms excluded','end EvenChanges',''])
    return '\n'.join(lines).encode(),indices


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('directory',type=Path)
    out=parser.parse_args().directory
    out.mkdir(exist_ok=True,parents=True)
    data,indices=module()
    (out/'EvenChanges.lean').write_bytes(data)
    (out/'indices.json').write_text(json.dumps(indices,sort_keys=True,indent=1)+'\n')
    print(json.dumps(dict(EvenChanges=sha256(data).hexdigest()),indent=2))
