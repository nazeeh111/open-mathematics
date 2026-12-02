"""Exact all-length block-code and Laurent-Gram certificate for quartic filters.

Run beside low_degree.py, prefix_filters.py and deflate.py. No length cutoff or
raw search is used. Finite DFA equivalence proves the accepted language exactly.
"""
import json
import low_degree as L
import prefix_filters as P
from filter_blocks import control_pairs


from filter_blocks import blocks_and_equivalence, columns, divide, gcd, golay, trim


def modular_structure(w, root, u, v):
    alpha, rem = divide(u[0], w)
    assert not rem
    beta, rem = divide(v[0], w)
    assert not rem
    inverse = pow(root, -1, 5)
    reciprocal = tuple(reversed(w))
    for col, coefficient in ((u, alpha), (v, beta)):
        _, rem = divide(col[1], reciprocal)
        assert not rem
        actual, _ = divide(col[1], reciprocal)
        assert actual == trim(inverse*x % 5 for x in coefficient)
    assert len(gcd(w, reciprocal)) == 1
    degree = len(alpha) - 1
    assert degree in (1, 3)
    g = (0,) * (5-degree) + tuple(reversed(alpha))
    kappa = next(c for c in (2, 3) if trim(c*x % 5 for x in g) == beta)
    assert kappa*kappa % 5 == 4 and len(gcd(alpha, g)) == 1
    return alpha, beta, kappa


def verify_controls(w, root, u, v):
    measured = []
    for m, name, e, f in control_pairs():
        golay(e, f)
        a = tuple(u[0][j]*x + v[0][j]*y for x, y in zip(e, f) for j in range(10))
        b = tuple(u[1][j]*x + v[1][j]*y for x, y in zip(e, f) for j in range(10))
        golay(a, b)
        L.verify_word(list(zip(a, b)), w, 5, root)
        # Quotient convention: X=A,Y=B. Their quotient has exact degree four.
        quotient_degree = len(a) - 1 - (len(gcd(a, b)) - 1)
        assert quotient_degree == 4
        # Common-factor convention: X=B*,Y=A (one reversal preserves Golay).
        x, y = tuple(reversed(b)), a
        golay(x, y)
        common_degree = len(gcd(x, y)) - 1
        assert (common_degree == 4) == (m % 5 != 0)
        measured.append(dict(m=m, seed=name, quotient_degree=quotient_degree,
                             common_degree=common_degree))
    return measured


def main():
    records = list(P.cases(4))
    checked, controls = 0, 0
    for root in (2, 3):
        filters = set()
        for record in records:
            filters.update(w for w in P.field_solutions(record, 5, root)[0] if any(w[1:-1]))
        accepted = []
        for w in sorted(filters):
            automaton = L.graph(w, 5, root)
            if P.shortest_word(automaton) is None:
                continue
            blocks, paired_states = blocks_and_equivalence(automaton, 10)
            u, v = columns(blocks, 10)
            alpha, beta, kappa = modular_structure(w, root, u, v)
            measured = verify_controls(w, root, u, v)
            checked += 1
            controls += len(measured)
            accepted.append(w)
            print(json.dumps(dict(type='certified_filter', root=root, coefficients=w,
                                  language_product_states=paired_states, block_size=10,
                                  blocks=[[''.join('+' if x==1 else '-' for x in row)
                                           for row in zip(*word)] for word in sorted(blocks)],
                                  columns=[u, v], alpha=alpha, beta=beta, kappa=kappa,
                                  controls=measured)), flush=True)
        assert len(accepted) == 8
    assert checked == 16 and controls == 80
    print(json.dumps(dict(type='complete', filter_root_cases=checked, positive_controls=controls,
                          conclusion='quartic filter iff a ten-block lift; sharp gcd four additionally requires 5 not dividing outer length')))


if __name__ == '__main__':
    main()
