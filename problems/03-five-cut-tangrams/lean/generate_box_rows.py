"""Turn the untrusted rectangle proposals into closed Lean replay obligations."""
from pathlib import Path
import argparse

ROOT = Path(__file__).resolve().parent


def tree(lines):
    kind, *numbers = next(lines).split()
    if kind == 'B':
        return '(.leaf ⟨' + ', '.join(numbers) + '⟩)'
    if kind == 'R':
        return '(.residual ' + ' '.join(numbers) + ')'
    constructor = {'S': '.splitStart', 'E': '.splitEnd'}[kind]
    return '(' + constructor + ' ' + numbers[0] + ' ' + tree(lines) + ' ' + tree(lines) + ')'


def cases(var, values, index):
    choices = ' ∨ '.join(f'{var}.val = {v}' for v in values)
    return f'  have parts : {choices} := by omega\n  rcases parts with ' + ' | '.join(f'h{v}' for v in values) + '\n'+''.join(
        f'  · have he : {var} = ({v} : Fin 17) := Fin.ext h{v}\n    subst {var}\n    exact {index(v)}\n'
        for v in values)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('rectangles', type=Path)
    args=ap.parse_args()
    dest=ROOT/'BoxRows'
    dest.mkdir(exist_ok=True)
    for a in range(17):
        ns=f'Tangrams.Certificate.Row{a}'
        source = ['import BoxCheckData', 'set_option maxHeartbeats 0',
                  'set_option maxRecDepth 32768', 'set_option exponentiation.threshold 65536',
                  'namespace '+ns, 'open Tangrams.Boxes', '']
        for b in range(17):
            if a==b: continue
            for interior in ([False,True] if b==(a+1)%17 else [False]):
                tag='i' if interior else 's'
                key=f'{a}_{b}_{tag}'
                with (args.rectangles/(key+'.txt')).open() as lines:
                    expression=tree(lines)
                    if next(lines,None) is not None: raise ValueError('unused nodes')
                source += [f'private def data_{key} : Tree :=', expression, '',
                        f'theorem join_{key} : Certified {a} {b} {str(interior).lower()} :=',
                        f'  ⟨data_{key}, by decide +kernel⟩','']
        other=[b for b in range(17) if b!=a]
        source += [f'theorem crossing (b : Fin 17) (different : ({a} : Fin 17) ≠ b) : Certified {a} b false := by',
                   f'  have hv : b.val ≠ {a} := fun eq => different (Fin.ext eq).symm',
                   cases('b',other,lambda b:f'join_{a}_{b}_s'),
                   f'theorem interior : Certified {a} (nextLetter {a}) true := join_{a}_{(a+1)%17}_i','end '+ns]
        (dest/f'Row{a}.lean').write_text('\n'.join(source)+'\n')
    proof = [f'import BoxRows.Row{a}' for a in range(17)]
    proof += ['import BoxCheck','import WeightDispatch','import Window17Acceptance','import Minimum','',
              'namespace Tangrams','open Certificate','',
              'theorem concrete_local : Upper.LocalAvoidance ConcreteWindow17.code := by',
              '  apply local_from_rows Exceptional.flag_reject_weighted',
              '  · intro a',
              *['    '+line[2:] for line in cases('a',list(range(17)),lambda a:f'Row{a}.interior').splitlines()],
              '  · intro a b distinct',
              *['    '+line[2:] for line in cases('a',list(range(17)),lambda a:f'Row{a}.crossing b distinct').splitlines()],
              '',
              'theorem five_is_least : Admits 5 ∧ ∀ q, Admits q → 5 ≤ q :=',
              '  least_of_upper (ConcreteWindow17.five_letter_upper concrete_local)',
              '',
              '#print axioms five_is_least','end Tangrams']
    (ROOT/'Exact.lean').write_text('\n'.join(proof)+'\n')


if __name__=='__main__': main()
