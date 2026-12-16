"""Emit the literal integer data for the order-eighteen certificate."""
from pathlib import Path
from json import loads

root = Path(__file__).resolve().parents[1] / 'pencils'
print('import Std\nnamespace AJTPencil')
for d in (9,10):
    u, v, t = loads((root/f'pencil{d}.json').read_text())
    print(f'def row{d} : List Int := {u}')
    print(f'def tri{d} : List Int := {v}')
    print(f'def costs{d} : List (Nat × Nat × Int) := {list(map(tuple,t))}')
print('end AJTPencil')
