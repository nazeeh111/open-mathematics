"""Small exact end-to-end checks. No downloaded data or special dependencies."""
import random
from collections import Counter
from itertools import product

from compile_ordered import Compiler, evaluate, leaves
from ordered import Program
from finite_products import Semigroup


def check_products():
    results = Counter()
    rng = random.Random(9919)
    for n in range(1, 4):
        letters = tuple(range(n))
        for row in product(letters, repeat=n*n):
            if len(set(row)) != n:
                continue
            table = tuple(row[j*n:(j+1)*n] for j in letters)
            if not all(table[table[a][b]][c] == table[a][table[b][c]] for a,b,c in product(letters,repeat=3)):
                continue
            S = Semigroup(table)
            results['semigroups'] += 1
            for u in S.all:
                K = frozenset().union(*(S.ideals[c] for h,c in zip(S.h,S.base) if u in h))
                assert K == S.ideals[u]
            for p,q,t in product(range(n+1),repeat=3):
                for u in S.all:
                    if S.word([p,u,t]) != p or S.word([t,u,q]) != q:
                        continue
                    for v in S.same[S.signature[u]]:
                        assert S.word([p,v,q]) == S.word([p,u,q])
                        results['cyclic_swaps'] += 1
            if not S.rect:
                results['nonrect'] += 1
                continue
            results['rect'] += 1
            def exact(i):
                yield from ()
                return word[i]
            def test(i, h):
                yield from ()
                return word[i] in h
            words = [word for ell in (1, 2, 3, 4) for word in product(letters,repeat=ell)]
            words += [tuple(rng.choices(letters, k=35)) for k in range(15)]
            for word in words:
                run = S.multiply_rectangular(tuple(range(len(word))), test, exact, results)
                try:
                    next(run)
                    raise AssertionError('Pure semigroup test should have no raw probes')
                except StopIteration as done:
                    assert done.value == S.word(word)
                    results['interval_words'] += 1
    print('finite products', dict(results))


def check_program(p, tally, oracle=None):
    stats = Counter()
    n = len(p.layers)
    c = Compiler(p)
    tree, missed, _, mistakes = c.expand(n)
    assert missed == 0
    tally['programs'] += 1
    tally['leaves'] += leaves(tree)
    tally['max_mistakes'] = max(tally['max_mistakes'], mistakes)
    for x in product((0,1), repeat=n):
        value = p(x)
        if oracle:
            assert value == oracle(x)
        assert evaluate(tree, x) == value
        tally['assignments'] += 1
    x = tuple(i%2 for i in range(n))
    assert c.trace(dict(enumerate(x)), stats) == p(x)
    tally.update(stats)


def repeated_examples():
    # A decision list, parity, a capped counter and two overlapping finite-state tests.
    def stationary(n, a, b, yes):
        return Program(((a,b),)*n, tuple(int(i in yes) for i in range(len(a))))
    yield stationary(8, (0,1), (1,1), {1})
    yield stationary(7, (0,1), (1,0), {1})
    yield stationary(8, (0,1,2), (1,2,2), {2})
    yield stationary(7, (0,1,2), (1,2,0), {1})
    yield stationary(6, (1,0,2), (0,2,1), {0})
    # Repeated pairs encode AND then OR. Squared transition sets stabilize.
    yield Program((((0,0,2),(1,1,2)),((0,0,2),(0,2,2)))*4, (0,0,1))
    # Every XOR pair is one branching-program letter with a non-cube positive set.
    yield Program((((0,1,2),(1,0,2)),((0,2,2),(2,0,2)))*4, (0,0,1))
    rng = random.Random(811)
    for _ in range(18):
        n, w = rng.randrange(2,8), rng.randrange(2,4)
        yield Program(tuple(tuple(tuple(rng.choices(range(w),k=w)) for _ in range(2))
                            for _ in range(n)),tuple(rng.choices((0,1),k=w)))


def check_programs():
    results = Counter()
    for p in repeated_examples():
        check_program(p, results)
    print('programs', dict(results))
    assert results['races'] and results['nonrect'] and results['rect']


def check_larger():
    results = Counter()
    # A rare-event threshold on 80 bits. The compiler should not have to enumerate the cube.
    n = 80
    p = Program((((0,1,2),(1,2,2)),)*n,(0,0,1))
    compiler = Compiler(p)
    samples = [tuple(int(k==i or k==j) for k in range(n)) for i in (0,n//2,n-1) for j in (-1,2,n-2)]
    samples += [(0,)*n,(1,)*n]
    for x in samples:
        assert compiler.trace(dict(enumerate(x)),results) == int(sum(x)>=2)
    tree, missed, denom, _ = compiler.expand(9)
    for x in samples:
        assert isinstance(evaluate(tree, x), bool)
    assert missed == 10 and denom == 512 and leaves(tree)==46
    print('threshold-80', dict(results), 'ordinary leaves', leaves(tree),
          'unresolved', (missed, denom))


if __name__ == '__main__':
    if not __debug__:
        raise ValueError('Run without -O')
    check_products()
    check_programs()
    check_larger()
