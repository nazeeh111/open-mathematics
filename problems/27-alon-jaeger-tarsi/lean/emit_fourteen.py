"""Emit the exact integer coefficients used by both n=14 Lean replays."""
from itertools import combinations_with_replacement, product
from pathlib import Path
import json
import sys

cert = json.loads(Path(sys.argv[1]).read_text())
if cert['n'] != 14 or cert['allowed'] != [[0,4,0,0,1]]:
    raise ValueError('Unsupported certificate')
weights = iter(cert['multipliers'])
for name,keys,arity in [
    ('margin14',product(range(2),range(15)),2),
    ('dual14',combinations_with_replacement(range(15),2),2),
    ('moment14',product(range(2),range(1,15),(1,2)),3),
    ('inventory14',((i,) for i in range(8)),1),
]:
    print(f'def {name} : '+ 'Nat → '*arity+'Int')
    for key in keys:
        coefficient = next(weights)
        if type(coefficient) is not int:
            raise ValueError('Nonintegral multiplier')
        if coefficient:
            print('  | '+', '.join(map(str,key))+' => '+str(coefficient))
    print('  | '+', '.join('_'*arity)+' => 0\n')
if next(weights,None) is not None:
    raise ValueError('Extra multiplier')
print('def scale14 : Int :=',cert['scale'])
print('def lower14 : Int :=',cert['lower'])
