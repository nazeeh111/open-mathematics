"""Generate Lean proof requests for the adaptive partition of the square.

The generated shape contains only subdivision instructions. The
kernel computes all test values and rejects any false rectangle.
"""
from pathlib import Path
from runpy import run_path
import sys

folder = Path(__file__).resolve().parent
code = run_path(str(folder/'affine.py'))
Jet, S, test = (code[k] for k in ('Jet', 'S', 'test'))
space = 'Jet'


def go(n, i, j, m):
    if 4*(i+j)*max(i, j) <= m*m:
        t, u = divmod(S, 2*m)
        if u != 0:
            raise ArithmeticError('mesh')
        try:
            ok = test(Jet((2*i+1)*t, t), Jet((2*j+1)*t, 0, t)) > 0
        except ArithmeticError:
            ok = False
        if not ok:
            if n == 0:
                raise ArithmeticError('unresolved rectangle')
            ret = [go(n-1, 2*i+a, 2*j+b, 2*m) for b in range(2) for a in range(2)]
            return ((n, i, j, m), sum(x[1] for x in ret), ret)
    return ((n, i, j, m), 1, [])


def shape(t):
    if not t[2]:
        return '.leaf'
    return '(.node '+' '.join(map(shape, t[2]))+')'


def enclose(t, out):
    (n, i, j, m), cost, children = t
    if cost <= 19:
        name = f'piece{len(out)}'
        cmd = f'theorem {name} : cover {n} {i} {j} {m} = true :=\n  shape_ok {shape(t)} {n} {i} {j} {m} (by decide +kernel)\n'
        out.append((cmd, cost))
        return name
    return f'(join {n-1} {i} {j} {m} '+' '.join(enclose(x, out) for x in children)+')'


def render():
    pieces = []
    root = enclose(go(8, 0, 0, 2), pieces)
    groups = []
    total = 0
    for cmd, cost in pieces:
        if not groups or total+cost > 64:
            groups.append([])
            total = 0
        groups[-1].append(cmd)
        total += cost
    prefix = f'namespace Prophet58.Moment.{space}\n\nset_option maxHeartbeats 100000000\nset_option maxRecDepth 65536\n\n'
    end = f'\nend Prophet58.Moment.{space}\n'
    names = []
    for i, group in enumerate(groups):
        name = f'MomentData{i:02d}'
        names.append(name)
        s = 'import Prophet58.MomentShape\n\n'+prefix+'\n'.join(group)+end
        yield name, s
    imports = ''.join('import Prophet58.'+name+'\n' for name in names)
    s = imports+'\n'+prefix+'theorem checked : cover 8 0 0 2 = true :=\n  '+root+'\n'+end
    yield 'MomentData', s


if __name__ == '__main__':
    if len(sys.argv) != 2:
        raise SystemExit('Pass a directory for the generated data modules')
    dst = Path(sys.argv[1])
    dst.mkdir(parents=True, exist_ok=True)
    for name, s in render():
        f = dst/(name+'.lean')
        f.write_bytes(s.encode('utf-8'))
        print(name, s.count('.leaf'), s.count('decide +kernel'))
