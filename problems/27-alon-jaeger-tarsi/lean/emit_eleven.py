"""Export the arithmetic for excluding first distance at least eleven."""
import json
from pathlib import Path

u,v,empty = json.loads((Path(__file__).resolve().parents[1]/'pencils/pencil11.json').read_text())
if empty:
    raise ValueError('Distance eleven has no edge prices')
print('import Std\nnamespace AJTPencil')
print(f'def row11 : List Int := {u}')
print(f'def tri11 : List Int := {v}')
print('end AJTPencil')
