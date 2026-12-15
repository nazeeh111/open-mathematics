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
    for f in [project/'StripIndex.lean', *sorted(project.glob('StripData[0-9][0-9].lean'))]:
        for key, num, body in re.findall(
                r'def (mesh|test)(\d+) : (?:Slice|Test) := ⟨(.*?)⟩\n\n', f.read_text(), re.S):
            t = int(num)
            rows = re.findall(r'\[([^\]]+)\]', body)
            require(len(rows) == 3, 'row count')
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
    require(len(grid) == 217*3 and len(gates) == 216*3, 'missing row')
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
        if x >= 4:
            return knots[-1]+x-4
        i = int(x*24)
        return knots[i]+(x*24-i)*(knots[i+1]-knots[i])

    def diff(t, j, x):
        return 24*(value(t, j, x+Q(1, 24))-value(t, j, x))

    cnt = 0
    require(grid[216, 3][0] <= Q(19, 100), 'root')
    for (t, j), line in sorted(grid.items()):
        for i, v in enumerate(line):
            x = Q(i, 24)
            require(v >= 0 and v >= value(t, j-1, x+1), 'slot order')
            if t == 0:
                require(v+Q(1, 3) >= x-3+j, 'terminal')
            require(diff(t, j, x) <= diff(t, j, x+Q(1, 24)), 'convexity')
            if t == 216:
                continue
            price = grid[t+1, j][i]-v
            require(price >= 0, 'time direction')
            z, g = gates[t, j][i]
            lower = max(0, x-Q(1, 24))
            u = max(0, (t-max(0, 4-j-lower))/Q(216))
            check_jump(u, z, g)
            for r in (t, t+1):
                a = value(r, j-1, x+1-g)-value(r, j, x)
                b = max(0, a+g*diff(r, j, x)+price)
                require(Q(18, 5)*b+Q(125, 18)*b*b <= 216*price, 'endpoint price')
                cnt += 1
    require(cnt == 125712, 'missing endpoint')
    print('Rational endpoints', cnt, 'unique clock and jump triples',
          check_jump.cache_info().currsize)
    print('Root value', grid[216, 3][0])


if __name__ == '__main__':
    project = (Path(sys.argv[1]) if len(sys.argv) == 2 else
               Path(__file__).resolve().parents[2]/'monotonicity/lean/Prophet58')
    audit(*decode(project))
