"""Read all returned paths on four majority blocks and their dual."""
from fractions import Fraction
import paired
from trees import Node, demand
from verify_guards import audit
from verify_pair_votes import emit


def path(x):
    v = [(x >> (3*i) & 7).bit_count() >= 2 for i in range(4)]
    return int(any(a and b for a,b in zip(v,v[1:])))


def example(n, bound, eps, f, dual=False):
    full = (1 << n)-1
    values = tuple(1-f(full ^ x) if dual else f(x) for x in range(1 << n))
    probes = set()

    def ask(x):
        demand(0 <= x <= full and x not in probes, 'invalid or repeated membership')
        probes.add(x)
        return values[x]

    data, trace = {}, []
    tree = paired.learn(n, bound, eps, ask, data, trace=trace)
    wrong = audit(tree, n, values.__getitem__, data, eps)
    demand(len(probes) == data['queries'], 'query count')
    rows = []
    todo = [(tree,0)]
    while todo:
        t, used = todo.pop()
        if isinstance(t, Node):
            todo.extend([(t.low,used | t.bit),(t.high,used | t.bit)])
        else:
            rows.append(used)
    called = lambda mask: sum(1 << i for i in range(4) if mask & (7 << (3*i)))
    patterns = sorted({called(v) for v in rows})
    demand(data['queries'] == (448 if dual else 462), 'query transcript')
    demand(trace[-1][2] == 'pairs' and max(q.bit_count() for q in patterns) <= 3,
           'expected a skipped block')
    demand((data['leaves'], data['depth'], wrong) ==
           {Fraction(1, 8192):(126, 9, 0), Fraction(1, 32):(110, 8, 128),
            Fraction(1, 8):(78, 7, 512)}[eps], 'expanded outcomes')
    emit(n=n, bound=bound, dual=dual, epsilon=str(eps), errors=wrong,
         inputs=1 << n, final=trace[-1], data=data, groups=patterns)


if __name__ == '__main__':
    for dual in (False,True):
        for eps in (Fraction(1,8192),Fraction(1,32),Fraction(1,8)):
            example(12, 126, eps, path, dual)
