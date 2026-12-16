"""Regenerate the Lean integer inputs to the unconditional incidence bounds."""
from json import loads
from pathlib import Path

root = Path(__file__).resolve().parents[1] / 'pencils'
print('import Std\nnamespace AJTSupport')
print('abbrev Triple := Nat × Nat × Int')
for r in [2,3]:
    for d in [9,10]:
        data = loads((root/f'support{r}-{d}-{11+r}.json').read_text())
        row, dual, terms, pack, lines = data
        print(f'def rows{r}_{d} : List Int := {row}')
        print(f'def dual{r}_{d} : List Int := {dual}')
        for name, values in [
            ('tangent', [(g,k,x) for g,k,x in terms if k > 0]),
            ('psd', [(g,-k,x) for g,k,x in terms if k < 0]),
            ('through', list(map(tuple,pack))),
            ('line', list(map(tuple,lines))),
        ]:
            print(f'def {name}{r}_{d} : List Triple := {values}')
print('end AJTSupport')
