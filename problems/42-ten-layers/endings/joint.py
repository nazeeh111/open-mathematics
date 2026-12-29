"""Enumerate paired opening and ending constraints at a specified even width.

Cases are numbered from zero. The optional middle file supplies one matching
per line in the same notation as the example networks. This command checks
one proposed middle. Failure of a proposal leaves the case undecided.
"""
import argparse
from pathlib import Path
import sys

from endings import act, profiles, require
from placements import pieces

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))
import filters
from projections import matchings


def flip(x, n):
    return sum(1 << (n-j) for j in range(1, n) if x & (1 << j))


def reverse(p, n):
    return tuple(flip(a, n) for a in p)


def joint_cases(n):
    require(4 <= n <= 18 and n % 2 == 0, 'expected even width from 4 through 18')
    _, starts = filters.representatives(n)
    ends = sorted(pieces(n))
    for start in starts:
        symmetric = filters.reflect(start) == start
        for end in ends:
            if symmetric and reverse(end, n) < end:
                continue
            yield start, end


def code(n, end):
    s, t = end
    return ''.join('S' if s & (1 << k) else 'T' if t & (1 << k) else '.'
                   for k in range(1, n))


def as_line(row):
    return ' '.join(f'{i+1},{j+1}' for i, j in row)


def read_middle(path, n):
    rows = []
    for line in path.read_text(encoding='ascii').splitlines():
        row, seen = [], set()
        for token in line.split():
            i, j = [int(x)-1 for x in token.split(',')]
            require(0 <= i < j < n and not {i, j} & seen, 'invalid comparison')
            row.append((i, j))
            seen.update((i, j))
        rows.append(row)
    return rows


def image(n, rows):
    words = range(1 << n)
    for row in rows:
        words = {act(x, row) for x in words}
    return words


def signatures(n, words):
    """Unique necessary links on each level if it is to be left uncovered.

    The input must be the whole image of an ascending prefix. None denotes
    an impossible level. An empty set denotes an already sorted level.
    """
    table = [[[] for _ in range(n)] for _ in range(n)]
    for x in sorted(words):
        k = n - x.bit_count()
        y = x ^ ((1 << n) - (1 << k))
        while y:
            bit = y & -y
            table[k][bit.bit_length()-1].append(x)
            y -= bit
    ans = []
    for k, lists in enumerate(table):
        left = {tuple(v): i for i, v in enumerate(lists) if v and i < k}
        right = {tuple(v): i for i, v in enumerate(lists) if v and i >= k}
        require(len(left) + len(right) == sum(bool(x) for x in lists),
                'unexpected repeated error list')
        ans.append({(i, right[x]) for x, i in left.items()} if left.keys() == right.keys()
                   else None)
    return ans


def finish(n, levels, end):
    s, t = end
    v = set()
    f = []
    for k in range(1, n):
        if s & (1 << k):
            f.append((k-1, k))
        elif levels[k] is None or (levels[k] and not t & (1 << k)):
            return None
        else:
            v.update(levels[k])
    if 2*len(v) != len({i for edge in v for i in edge}):
        return None
    return sorted(v), f


def brute_six(words, end):
    """Small direct test with all penultimate matchings and no error lists."""
    s, t = end
    todo = []
    for x in words:
        k = 6 - x.bit_count()
        if not s & (1 << k):
            sorted_word = 64 - (1 << k)
            if x != sorted_word and not t & (1 << k):
                return False
            todo.append((x, sorted_word))
    return any(all(act(x, v) == target for x, target in todo)
               for v in matchings(tuple(range(6))))


def eleven_layers():
    """Carry new input labels through the full reference and recover its ending."""
    n = 18
    labels = [0]*n
    for j, site in enumerate([1,7,13,15,2,11,5,10,4,6,12,18,8,17,9,14,3,16]):
        labels[site-1] = j
    rows = []
    for row in read_middle(ROOT/'networks/18.txt', n):
        new = []
        for i, j in row:
            a, b = sorted((labels[i], labels[j]))
            labels[i], labels[j] = a, b
            new.append((a, b))
        rows.append(sorted(new))
    require(len(rows) == 11 and labels == list(range(n)), 'label transport')
    opening = ('C01',)*4 + ('S0',)
    require(rows[:2] == [sorted(row) for row in filters.network(opening)], 'opening')
    prefix = image(n, rows[:9])
    table = signatures(n, prefix)
    hits = []
    for k, (start, end) in enumerate(joint_cases(n)):
        if start != opening:
            continue
        result = finish(n, table, end)
        if result:
            v, f = result
            require(all(act(x, v+f) == (1 << n) - (1 << (n-x.bit_count()))
                        for x in prefix), 'incorrect reference completion')
            hits.append(k)
    require(hits, 'lost the reference solution')
    print('Reference at depth eleven has', len(hits), 'compatible representatives.',
          'First case', hits[0], flush=True)


def verify():
    for n, extra, count in ((4, 0, 4), (6, 0, 0), (6, 1, 33), (8, 1, 0)):
        known = {}
        accepted = tests = 0
        mids = [()] if not extra else list(matchings(tuple(range(n))))
        for start, end in joint_cases(n):
            if start not in known:
                prefix = image(n, filters.network(start))
                known[start] = []
                for m in mids:
                    words = {act(x, m) for x in prefix}
                    known[start].append((words, signatures(n, words)))
            for words, labels in known[start]:
                tests += 1
                pair = finish(n, labels, end)
                if n == 6:
                    require(bool(pair) == brute_six(words, end), 'direct test at six')
                if pair is None:
                    continue
                v, f = pair
                require(all(act(x, v+f) == (1 << n) - (1 << (n-x.bit_count()))
                            for x in words), 'incorrect completion')
                accepted += 1
        require(accepted == count, 'solved size disagrees')
        print(n, 4+extra, tests, accepted, flush=True)

    n = 18
    starts, reduced = filters.representatives(n)
    lines = [' '.join(row) for row in reduced]
    require(lines == (ROOT/'prefixes.txt').read_text().splitlines(), 'opening list')
    terminals = profiles(n)
    require(set(pieces(n)) == terminals, 'support list')
    fixed_left = sum(filters.reflect(row) == row for row in starts)
    fixed_right = sum(reverse(t, n) == t for t in terminals)
    total = sum(1 for _ in joint_cases(n))
    require((len(starts), fixed_left, len(terminals), fixed_right, total)
            == (651, 171, 269, 15, 88842), 'wrong count')
    print('18 wires have', total, 'paired cases before constraints on the middle.')
    eleven_layers()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--width', type=int, default=18)
    parser.add_argument('--case', type=int)
    parser.add_argument('--middle', type=Path)
    parser.add_argument('--verify', action='store_true')
    args = parser.parse_args()
    if args.verify:
        verify()
        return
    n = args.width
    require(not args.middle or args.case is not None, 'choose the case to check')
    for k, (start, end) in enumerate(joint_cases(n)):
        if args.case is not None and args.case != k:
            continue
        if args.case is None:
            print(k, code(n, end), *start)
            continue
        opening = list(filters.network(start))
        if args.middle is None:
            print('Boundary marks', code(n, end))
            print('The two opening layers are')
            for row in opening:
                print(as_line(row))
            return
        mid = read_middle(args.middle, n)
        require(n != 18 or len(mid) == 6, 'supply six middle layers')
        x = image(n, opening + mid)
        result = finish(n, signatures(n, x), end)
        if result is None:
            print('This middle fails the prescribed profile.', file=sys.stderr)
            raise SystemExit(1)
        v, f = result
        require(all(act(y, v+f) == (1 << n) - (1 << (n-y.bit_count()))
                    for y in x), 'failed direct check')
        for row in opening + mid + [v, f]:
            print(as_line(row))
        return
    require(args.case is None, 'case index out of range')


if __name__ == '__main__':
    main()
