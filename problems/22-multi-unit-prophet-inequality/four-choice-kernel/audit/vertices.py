"""Read the emitted Lean declarations and verify the price tests as fractions.

This pass does not call the profile constructor, polynomial checker or Lean.
It uses ordinary interpolation at rational coordinates, with endpoint
freedom checked by the convex conjugate of the quadratic payment.
"""
from fractions import Fraction as Q
from pathlib import Path
from functools import lru_cache
import re
import sys


def require(test, why):
    if not test:
        raise ArithmeticError(why)


def decode(project):
    grid, gates = {}, {}
    for f in [project/'RebateIndex.lean', *sorted(project.glob('RebateData[0-9][0-9].lean'))]:
        for key, num, body in re.findall(
                r'def (mesh|test)(\d+) : (?:Slice|Test) := ⟨(.*?)⟩\n\n', f.read_text(), re.S):
            t = int(num)
            rows = re.findall(r'\[([^\]]+)\]', body)
            require(len(rows) == 4, 'row count')
            for j, row in enumerate(rows, 1):
                if key == 'mesh':
                    a = [Q(int(x), 300_000_000_000) for x in row.split(',')]
                    data = grid
                else:
                    a = [(Q(int(z), 10**6), Q(int(g), 10**6))
                         for z, g in re.findall(r'⟨(\d+), (\d+)⟩', row)]
                    data = gates
                require((t, j) not in data and len(a) == 97, 'row shape')
                data[t, j] = a
    require(len(grid) == 121*4 and len(gates) == 120*4, 'missing row')
    return grid, gates


@lru_cache(None)
def check_jump(x, z, g):
    require(0 <= z < 256 and 0 <= g <= 1, 'jump range')
    require(x <= ((256-z)/(256+z))**128, 'log bound')
    require(1-x*(1+z) <= g, 'jump bound')


def audit(grid, gates):
    def value(t, j, x):
        if j == 0:
            return Q(0)
        knots = grid[t, j]
        if x >= 6:
            return knots[-1]+x-6
        i = int(x*16)
        return knots[i]+(x*16-i)*(knots[i+1]-knots[i])

    def diff(t, j, x):
        return 16*(value(t, j, x+Q(1, 16))-value(t, j, x))

    cnt = 0
    require(grid[120, 4][0] <= Q(187, 1000), 'root')
    for (t, j), line in sorted(grid.items()):
        for i, v in enumerate(line):
            x = Q(i, 16)
            require(v >= 0, 'nonnegativity')
            if t == 0:
                require(v+Q(5*j, 16) >= x-4+j, 'terminal')
            require(diff(t, j, x) <= diff(t, j, x+Q(1, 16)), 'convexity')
            if t == 120:
                continue
            price = grid[t+1, j][i]-v
            require(price >= 0, 'time direction')
            z, g = gates[t, j][i]
            lower = max(0, x-Q(1, 16))
            u = max(0, (t-max(0, 5-j-lower))/Q(120))
            check_jump(u, z, g)
            for r in (t, t+1):
                for delta in (Q(0), g):
                    a = value(r, j-1, x+1-delta)-value(r, j, x)
                    b = max(0, a+delta*diff(r, j, x)+price)
                    require(Q(17, 4)*b+8*b*b <= 120*price, 'endpoint price')
                    cnt += 1
    require(cnt == 186240, 'missing endpoint')
    print('Rational endpoints', cnt, 'unique clock and jump triples',
          check_jump.cache_info().currsize)
    print('Root value', grid[120, 4][0])


if __name__ == '__main__':
    project = (Path(sys.argv[1]) if len(sys.argv) == 2 else
               Path(__file__).resolve().parents[2]/'monotonicity/lean/Prophet58')
    audit(*decode(project))
