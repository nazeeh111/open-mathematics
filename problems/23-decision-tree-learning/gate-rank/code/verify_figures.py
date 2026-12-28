"""Read the actual TeX figures. Verify each drawn node and the variance curve."""
from fractions import Fraction
from math import comb
from pathlib import Path
import re

from verify_lookahead import criterion, exact, require, show, split


def risk(n, t):
    """Expected conditional variance of majority with t observed fair signs."""
    total = 0
    for ones in range(t+1):
        count = sum(comb(n-t, a) for a in range(n-t+1) if 2*(a+ones) > n)
        total += comb(t, ones)*count*((1 << (n-t))-count)
    return Fraction(total, 1 << (2*n-t))


def trace(n, h):
    values = [risk(n, t) for t in range(n+1)]
    return [a-values[min(n, t+h)] for t, a in enumerate(values)]


def plot_points():
    # Only the drawing uses rounded coordinates. The peak comparison is exact.
    points = trace(31, 7)
    return '\n'.join('  '+' '.join('(%s,%.7f)' % (i, float(points[i]))
                                   for i in range(start, min(start+4, len(points))))
                     for start in range(0, len(points), 4))


def check_plot(tex):
    points = trace(31, 7)
    require(max(points) == points[24] == risk(31, 24), 'peak')
    require(points[:25] == sorted(points[:25]), 'early trend')
    require(points[24:] == sorted(points[24:], reverse=True), 'late trend')
    require(tex.count(plot_points()) == 1, 'drawing data')
    show(n=31, horizon=7, cut=24, gains=[str(x) for x in points])


def check_addresses(tex):
    cells = re.findall(r'([0-3])/([0-3])/(g_[12]|f|0|1)(?=[,\}])', tex)
    require(len(cells) == 16, 'control table')
    data = {4*int(i)+int(j): v for i, j, v in cells}
    for x in range(16):
        expected = ('g_1' if x == 3 else 'g_2' if x == 12 else
                    '0' if not (x & 3) or not (x & 12) else
                    '1' if x & 3 == 3 or x & 12 == 12 else 'f')
        require(data[x] == expected, 'wrong address or terminal')
    for word in range(8):
        values = dict(zip(('g_1', 'g_2', 'f'), [(word >> i) & 1 for i in range(3)]))
        values.update({'0': 0, '1': 1})
        require(all(values[data[x]] <= values[data[x | (1 << i)]]
                    for x in range(16) for i in range(4)), 'decreasing control edge')
    show(controls=4, cells=len(cells), assignments=8)


def check_trees(tex):
    nodes = re.findall(r'\\(root|ask|leaf)at\{([ME][lr]*)\}\{(\d+)\}\{(\d+)\}\{([abcd01])\}', tex)
    edges = re.findall(r'\\splitat\{([ME][lr]*)\}\{([ME][lr]*)\}\{([ME][lr]*)\}', tex)
    info = {k: (tag, int(x), int(y), label) for tag, k, x, y, label in nodes}
    children = {u: (l, r) for u, l, r in edges}
    require(len(nodes) == len(info) == 26 and len(edges) == len(children) == 12, 'tree shape')
    for u, (l, r) in children.items():
        require(l == u+'l' and r == u+'r', 'branch names')
        require(info[l][1] < info[u][1] < info[r][1], 'branch order')
        require(info[l][2] == info[r][2] > info[u][2], 'child levels')
    # The four variables a,b,c,d are bits zero through three of each word.
    table = sum(int(bool(x & (x >> 1))) << x for x in range(16))
    require(exact(4, table) == (6, (1, 2)), 'optimal roots')
    for root, expected in [('M', 6), ('E', 8)]:
        visited, frontier = set(), {}
        for x in range(16):
            at = root
            while True:
                visited.add(at)
                tag, _, _, label = info[at]
                if len(at) == 3:
                    frontier.setdefault(at, []).append((table >> x) & 1)
                if tag == 'leaf':
                    require(label in '01' and int(label) == (table >> x) & 1, 'wrong leaf')
                    break
                require((tag == 'root') == (at == root), 'root decoration')
                at = children[at][x >> 'abcd'.index(label) & 1]
        require(visited == {k for k in info if k[0] == root}, 'unused vertex')
        require(len(visited) == 2*expected-1, 'leaf number')
        require(all(len(v) == 4 for v in frontier.values()), 'path masses')
        means = [Fraction(sum(frontier[k]), 4)
                 for k in sorted(frontier, key=lambda k: info[k][1])]
        score = sum(t*t for t in means)/4
        numerator = 12 if root == 'M' else 13
        require(score == Fraction(numerator, 32), 'mean square')
        for entropy in (False, True):
            value, costs, _ = criterion(entropy)
            horizon = 1 if root == 'M' else 2
            require(costs(4, table, horizon) == expected, 'repeated optimization')
            # Check the entire displayed continuation against a fresh horizon.
            def inspect(node, variables, word):
                kind, _, _, label = info[node]
                if kind == 'leaf':
                    return
                i = variables.index(label)
                require(i in value(len(variables), word, horizon)[1], 'unauthorized split')
                for child, w in zip(children[node], split(len(variables), word, i)):
                    inspect(child, variables.replace(label, ''), w)
            inspect(root, 'abcd', table)
        show(tree=root, table=table, leaves=expected, labels=16,
             means=[str(t) for t in means], score=str(score))


if __name__ == '__main__':
    source = (Path(__file__).resolve().parent.parent/'lookahead.tex').read_text()
    check_trees(source)
    check_plot(source)
    check_addresses(source)
