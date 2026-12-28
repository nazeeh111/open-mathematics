"""Tiny independent SAT checks for the example map and exported DIMACS."""
from io import StringIO
from intervals import Formula
from wheels import SMALL


def satisfying(clauses, values=frozenset()):
    """Unit propagation plus branching, for these small checks only."""
    while clauses:
        forced = {t[0] for t in clauses if len(t) == 1}
        if () in clauses or any(-q in forced for q in forced):
            return None
        if not forced:
            lit = min(clauses, key=len)[0]
            for d in (lit, -lit):
                result = satisfying(clauses+[(d,)], values)
                if result is not None:
                    return result
            return None
        values = values | forced
        clauses = [tuple(i for i in t if -i not in forced)
                   for t in clauses if not forced.intersection(t)]
    return values


def parse_and_solve(model):
    stream = StringIO()
    model.dimacs(stream)
    rows = [s for s in stream.getvalue().splitlines() if not s.startswith("c")]
    tag, name, n, m = rows[0].split()
    assert tag == "p" and name == "cnf"
    assert all(row.endswith(" 0") for row in rows[1:])
    clauses = [tuple(map(int, row.split()[:-1])) for row in rows[1:]]
    assert len(clauses) == int(m)
    assert max(abs(i) for t in clauses for i in t) == int(n)
    return satisfying(clauses)


if __name__ == "__main__":
    tetra = {0:(0,1,2), 1:(0,1,3), 2:(0,2,3), 3:(1,2,3)}
    assert parse_and_solve(Formula(tetra, (0,1,2), set()))
    for y, ok in ((0,True), (2,False), (3,True)):
        x, z = sorted(set(SMALL[1])-{y})
        assert bool(parse_and_solve(Formula(SMALL, (x,y,z), set()))) == ok
    for edge in [(0,1), (0,5), (1,5)]:
        model = Formula(SMALL, (0,2,3), {edge})
        answer = parse_and_solve(model)
        assert answer and sum(g in answer for g in model.gap.values()) == 1
    print("Passed the tetrahedron and six marked instances on the ten-site map.")
