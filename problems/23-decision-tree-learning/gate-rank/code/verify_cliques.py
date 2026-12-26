"""Check the local obstruction without relying on its discovery search.

The compact upper certificates are prefix strings. A digit names
a control. A dash says that the compatible rows all give one label.
"""
from functools import cache
from itertools import combinations, product
from json import dumps

from trees import bits, demand, leaves, summary, unfold


ROWS = ((22, 25, 26, 28, 37, 38, 41, 42, 49),
        (17, 18, 20, 36, 40, 48),
        (7, 22, 25, 26, 28, 33, 38, 42),
        (7, 17, 18, 20, 33, 36, 40, 48))

CERTIFICATES = ("320-4-5--10-5--45---45-01---012----",
                "45-23---0125-----",
                "102-3-4--53-4---230-5--45---045----",
                "045-23---125----451-2----")
TABLES = tuple(tuple(int(any(x & p == p for p in row)) for x in range(64)) for row in ROWS)


def read_tree(table, code):
    def decode(words):
        j = next(chars)
        if j == '-':
            outputs = {table[x] for x in words}
            demand(len(outputs) == 1, 'nonconstant or unreachable stop')
            return outputs.pop()
        i = 1 << int(j)
        demand(0 < i < 64, 'control index')
        return i, decode([x for x in words if not x & i]), decode([x for x in words if x & i])

    chars = iter(code)
    route = decode(range(64))
    demand(next(chars, None) is None, 'extra code')
    return route


def minimax(values, prices):
    @cache
    def at(words):
        if all(values[x] == values[words[0]] for x in words):
            return 0, ()
        costs = []
        for i, price in enumerate(prices):
            if not (words[0] ^ words[-1]) & (1 << i):
                continue
            a = tuple(x for x in words if not x & (1 << i))
            b = tuple(x for x in words if x & (1 << i))
            costs.append(price+max(at(a)[0], at(b)[0]))
        return min(costs), tuple(costs)

    result = at(tuple(range(len(values))))
    at.cache_clear()
    return result


def gate():
    for a, b, c, d in zip(*TABLES):
        demand((a, d) == (b & c, b | c), 'switch interaction')
    optimal = []
    routes = []
    for j, (table, code) in enumerate(zip(TABLES, CERTIFICATES)):
        for i in bits(63):
            demand(any(table[x] != table[x ^ i] for x in range(64)), 'nonessential column')
        route = read_tree(table, code)
        d, row = minimax(table, (1,)*6)
        root_mask = sum(1 << k for k, v in enumerate(row) if v == d)
        low = [sum(y for x, y in enumerate(table) if not x & i) for i in bits(63)]
        demand(d == 5 and all(c == 6 or not (w & 1) for c, w in zip(row, low)), 'parity')
        demand(root_mask == (8, 55, 2, 53)[j], 'admissible roots')
        demand(all(row[v] == 1+max(
            minimax(tuple(y for x, y in enumerate(table) if (x >> v & 1) == z),
                    (1,)*5)[0] for z in (0, 1)) for v in range(6)), 'compacted recursion')
        routes.append(route)
        optimal.append(root_mask)
        print(dumps(dict(case='control', index=j, truth=hex(sum(y << x for x, y in enumerate(table))),
                         root_costs=row, roots=root_mask, low_counts=low, code=code), sort_keys=True))
    for b in (1, 2):
        demand(not optimal[0] & optimal[b], 'common root')
        demand(TABLES[0] != TABLES[b], 'redundant switch')
    logic = tuple(v for table in TABLES for v in table)
    # In the two switch settings 00 and 10, the parity on every
    # low face is different. A fully probed path with no switch
    # reads has the same contribution in both settings.
    for i in bits(63):
        parity = [sum(v for z, v in enumerate(table) if not z & i) % 2
                  for table in TABLES]
        demand(parity[0] != parity[1] and any(parity[j] for j in (0, 2)),
               'incompatible first tests')
    tests = []
    for a, b in combinations(range(8), 2):
        i, j = 1 << a, 1 << b
        words = [x for x in range(256) if not x & (i | j)
                 and logic[x] != logic[x | i | j] and logic[x | i] == logic[x | j]]
        demand(bool(words) == (a < 6), 'noninteraction')
        if words:
            tests.append([a, b, words[0]])
    demand(19**40 >= 4*19*17**40, 'recursive comparison')
    print(dumps(dict(case='pairs', witnesses=tests), sort_keys=True))
    d, row = minimax(logic, (3,)*6+(1, 1))
    demand((d, row) == (17, (19,)*6+(17, 17)), 'weighted check')
    # Expand triple tests as physical ANDs. All children are created afresh.
    def step(state):
        if state == 'x':
            return 1, 'low', 'high'
        if state in ('low', 'high'):
            q = int(state == 'high')
            return 2, (routes[q], 0), (routes[q+2], 0)
        route, offset = state
        if isinstance(route, int):
            return route
        i, left, right = route
        test = 1 << (2+3*(i.bit_length()-1)+offset)
        return test, (left, 0), (right, 0) if offset == 2 else (route, offset+1)

    def raw(x):
        z = sum(1 << k for k in range(6) if x >> (2+3*k) & 7 == 7)
        return TABLES[x & 3][z]

    tree = unfold('x', step)
    answer = checked = 0
    for used, ones, value in leaves(tree):
        demand(used < 1 << 20, 'variable outside domain')
        other = ones | (((1 << 20)-1) ^ used)
        demand(raw(ones) == raw(other) == value, 'physical leaf')
        mass = 1 << (20-used.bit_count())
        checked += mass
        answer += value*mass
    size, depth = summary(tree)
    demand(depth == d and checked == 1 << 20, 'wrong expansion')
    # For each logical zero of a triple there are seven physical words.
    direct = sum(TABLES[b][z]*7**(6-z.bit_count()) for b in range(4) for z in range(64))
    demand(answer == direct, 'accepted mass')
    print(dumps(dict(case='expanded', leaves=size, depth=depth, inputs=checked, ones=answer,
                     root_costs=row), sort_keys=True))


def delayed():
    # The first four bits are controls. Each addresses its own AND pair.
    def value(x):
        c = x & 15
        return int(c.bit_count() > 1 or any((x >> (4+2*(i.bit_length()-1))) & 3 == 3
                                           for i in bits(c)))

    def check(zeros):
        free = [i for i in range(4) if not zeros & ((1 << i) | (3 << (4+2*i)))]
        demand(free, 'no intact address')
        for i in free:
            for z in range(4):
                w = (1 << i) | (z << (4+2*i))
                demand(not zeros & w and value(w) == int(z == 3), 'lost both labels')
        return len(free)

    control_one = 1 | (3 << 4)
    demand(value(control_one) != value(control_one & ~1), 'early loss')
    checked = []
    for j in range(4):
        counts = [check(sum(1 << i for i in positions)) for positions in combinations(range(12), j)]
        checked.append([len(counts), min(counts)])
    print(dumps(dict(case='delay', lower=[4, 3, 2, 1], tested=checked), sort_keys=True))


def coupling():
    # All pairs of overwrites on fresh uniform bits of a majority.
    for n in (1, 3, 5):
        tables = {}
        for assignment in product((-1, 0, 1), repeat=n):
            fixed = sum(1 << i for i, b in enumerate(assignment) if b >= 0)
            ones = sum(1 << i for i, b in enumerate(assignment) if b == 1)
            tables[assignment] = sum(1 << x for x in range(1 << n)
                                      if ((x & ~fixed) | ones).bit_count()*2 > n)
        live = faces = 0
        mask = (1 << (1 << n))-1
        for u in tables.values():
            if u in (0, mask):
                continue
            live += 1
            for v in tables.values():
                a = ((mask ^ u) & ~v).bit_count()
                b = (v & ~u).bit_count()
                c = (u & ~v).bit_count()
                d = (u & v).bit_count()
                demand(b*c <= a*d, 'negative association')
                lo, hi = (a+b+1)//2, (c+d+1)//2
                demand((a >= lo and d >= hi) or (a >= lo and c >= hi)
                       or (b >= lo and d >= hi), 'decreasing required')
                if 2*v.bit_count() == 1 << n:
                    demand(a >= lo and d >= hi, 'no identity')
                faces += 1
        print(dumps(dict(case='joint', bits=n, assignments=len(tables), live=live,
                         pairs=faces), sort_keys=True))


if __name__ == '__main__':
    gate()
    delayed()
    coupling()
