"""Produce literal inputs to the weighted certificate checker."""
from pathlib import Path

root = Path(__file__).resolve().parents[2]


def values(file, tag):
    return [tuple(map(int, s.split()[1:]))
            for s in (root/file).read_text().splitlines() if s.startswith(tag+' ')]


def table(file):
    out, done = [], []
    rank = None
    for s in (root/file).read_text().splitlines():
        fields = s.split()
        if fields[0] == 'rank':
            assert rank is None
            rank = int(fields[1])
        elif fields[0] == 'complete':
            assert rank and fields[1:] == ['1']
            done.append(rank)
            rank = None
        elif fields[0] in ('floor', 'high'):
            assert rank is not None
            record = [rank, *map(int, fields[1:])]
            if fields[0] == 'floor':
                record.insert(2, 0)
            assert len(record) == 4
            out.append(tuple(record))
        else:
            raise ValueError(fields)
    assert done == [3, 4] and rank is None
    return out


def emit(name, data):
    n = len(data[0])
    assert all(len(row) == n for row in data)
    print('def '+name+' : List (' + ' × '.join(['Nat']*n) + ') := [')
    print(',\n'.join('  '+str(x) for x in data)+']\n')


print('import Std\nnamespace IrvingLeather.Threshold\n')
emit('mainTrace', table('classify.txt'))
emit('auditTrace', table('classify-audit.txt'))
emit('tests', values('classify-join.txt', 'test'))
emit('top', [tuple(map(int, s.split()))
             for s in (root/'rank-polynomial.txt').read_text().splitlines()[1:]])
print('end IrvingLeather.Threshold')
