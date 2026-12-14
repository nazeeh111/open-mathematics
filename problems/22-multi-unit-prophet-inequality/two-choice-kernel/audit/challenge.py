"""Negative tests for the finite and continuous two-choice certificates."""
from pathlib import Path
from runpy import run_path

ANC = Path(__file__).resolve().parent.parent/'anc'
A = run_path(str(ANC/'check.py'))
B = run_path(str(ANC/'tail.py'))
C = run_path(str(ANC/'curves.py'))


def reject(label, fn, *args):
    try:
        fn(*args)
    except ArithmeticError as e:
        print(label, 'rejected by', e)
    else:
        raise AssertionError('accepted ' + label)


def run():
    rows = {n: (h, d, cells) for n, h, d, cells in A['read'](ANC/'inputs.txt')}
    h, d, cells = rows[104]
    A['examine'](104, h, d, cells)
    reject('intercept correction removed', A['examine'], 104, h, d,
           [(j, p, v, 0) for j, p, v, e in cells])
    reject('target changed', A['examine'], 104, h+10**8, d, cells)
    reject('one interval omitted', A['examine'], 104, h, d, cells[:-1])
    reject('forced height changed', A['examine'], 104, h, d+10**11, cells)
    h, d, cells = rows[5]
    j, p, v, e = cells[1]
    c = cells.copy()
    c[1] = (j, cells[0][1]-1, v, e)
    reject('reversed endpoint', A['examine'], 5, h, d, c)
    curves = list(C['steps']())
    reject('tail omitted', B['potentials'], curves[:-1])
    i, p, q, a, b = curves[12]
    for label, bad in [('excess logarithm', (i, 8*10**6, q, a, b)),
                       ('insufficient slope', (i, p, q, 0, b)),
                       ('incorrect order', (i, p, q, b+1, b))]:
        reject(label, B['potentials'], curves[:12]+[bad]+curves[13:])
    print('Nine negative tests passed')


if __name__ == '__main__':
    run()
