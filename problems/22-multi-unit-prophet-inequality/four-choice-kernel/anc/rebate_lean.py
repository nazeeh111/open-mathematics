"""Render proof terms for the time-space comparisons in the four-choice proof."""
from pathlib import Path
from runpy import run_path
import sys

P = run_path(str(Path(__file__).with_name('profile.py')))
B, H, I = P['B'], P['H'], P['I']
SIZE = 8


def header(imports):
    return ''.join('import Prophet58.'+d+'\n' for d in imports) + """
namespace Prophet58.Rebate

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

"""


def end():
    return 'end Prophet58.Rebate\n'


def integers(v):
    lines = [', '.join(str(x) for x in v[j:j+8]) for j in range(0, len(v), 8)]
    return '['+',\n    '.join(lines)+']'


def slice_at(i, g):
    return f'def mesh{i} : Slice := ⟨\n  '+',\n  '.join(integers(g[j]) for j in [1, 2, 3, 4])+'⟩\n\n'


def tests(t):
    def row(j):
        out = []
        for i in range(I+1):
            z, g = P['jump'](P['node'](t, j, i))
            out.append(f'⟨{z}, {g}⟩')
        return integers(out)
    return f'private def test{t} : Test := ⟨\n  '+',\n  '.join(row(j) for j in [1, 2, 3, 4])+'⟩\n\n'


def render():
    profiles = list(P['grids']())
    endpoints = list(range(0, B, SIZE))+[B]
    common = header(['RebateChain'])
    for i in endpoints:
        common += slice_at(i, profiles[i])
    yield 'RebateIndex', common+end()
    parts, goals = [], []
    for l, h in zip(endpoints, endpoints[1:]):
        block = header(['RebateIndex'])
        for i in range(l+1, h):
            block += 'private '+slice_at(i, profiles[i])
        for i in range(l, h):
            block += tests(i)
        block += f'private def segment{l} : List (Slice × Test) := [\n  '
        block += ',\n  '.join(f'(mesh{i+1},test{i})' for i in range(l, h))+']\n\n'
        block += f"""theorem segment{l}_ok : Run {l} {h} mesh{l} mesh{h} := by
  apply chunk segment{l} (t := {l}) (a := mesh{l})
  decide +kernel

"""
        name = f'RebateData{l//SIZE:02d}'
        parts.append(name)
        goals.append(f'segment{l}_ok')
        yield name, block+end()
    while len(goals) > 1:
        goals = [f'(join {a} {b})' for a, b in zip(goals[::2], goals[1::2])] + (
            [goals[-1]] if len(goals)%2 else [])
    yield 'RebateData', header(parts)+f"""theorem complete : Certified := by
  refine ⟨mesh0,mesh{B},?_,{goals[0]},?_⟩
  · decide +kernel
  · decide +kernel

"""+end()


if __name__ == '__main__':
    if len(sys.argv) != 2:
        raise SystemExit('Expected a target directory')
    dest = Path(sys.argv[1])
    dest.mkdir(parents=True, exist_ok=True)
    for name, body in render():
        (dest/(name+'.lean')).write_text(body, encoding='utf-8')
