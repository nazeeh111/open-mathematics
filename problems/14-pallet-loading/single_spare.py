"""Solve the fixed-rank problem of single-spare.tex, Theorem 1.1.

List indices in Python start at zero. A,B hold nonnegative phases
from bottom to top. X,Y give counts below the openings at cuts 0,D.
A shuffle gives the counts of Bs below successive As.

solve(), accepts() and spans() take polynomial time in the binary length.
rows() is an explicit constructor with cost dependent on numerical sizes.
"""
from criterion import Checks


def clauses(C):
    """Emit integer clauses, with the empty clause denoting rejection.

    Variable 1 + side*u*v + i*v + j means B[j] is below A[i] on
    side 0 (left) or 1 (right). Negative integers denote negations.
    """
    u, v = C.u, C.v

    def variable(side, i, j):
        return 1 + side*u*v + i*v + j

    if not C.ok:
        yield ()
        return
    for side, (p, q) in enumerate((C.X, C.Y)):
        for i in range(u):
            for j in range(v):
                z = variable(side, i, j)
                if i+1 < u:
                    yield (-z, z+v)
                if j > 0:
                    yield (-z, z-1)
                if i < p and j >= q:
                    yield (-z,)
                if i >= p and j < q:
                    yield (z,)
    for side, i, j, value in C.unary:
        z = variable(side, i, j)
        yield (z if value else -z,)
    for i, j, k, l, value in C.pairs:
        x, y = variable(0, i, j), variable(1, k, l)
        yield (-x, y) if value else (x, -y)


def _satisfy(size, formula):
    """Iterative strongly connected components on the implication graph."""
    graph = [[] for _ in range(2*size)]
    back = [[] for _ in graph]

    def idx(literal):
        return 2*(abs(literal)-1) + int(literal < 0)

    for clause in formula:
        if not clause:
            return None
        a, b = idx(clause[0]), idx(clause[-1])
        for x, y in ((a ^ 1, b), (b ^ 1, a)):
            graph[x].append(y)
            back[y].append(x)
    seen, order = set(), []
    for x in range(len(graph)):
        if x in seen:
            continue
        stack = [x]
        while stack:
            y = stack.pop()
            if y < 0:
                order.append(~y)
            elif y not in seen:
                seen.add(y)
                stack.append(~y)
                stack.extend(graph[y])
    component = [-1]*len(graph)
    for k, x in enumerate(reversed(order)):
        if component[x] >= 0:
            continue
        stack = [x]
        while stack:
            y = stack.pop()
            if component[y] < 0:
                component[y] = k
                stack.extend(back[y])
    truth = []
    for i in range(0, len(graph), 2):
        if component[i] == component[i+1]:
            return None
        truth.append(component[i] > component[i+1])
    return truth


def solve(a, b, A, B, X, Y, D):
    """One compatible pair of shuffles, or None. X and Y must be fixed."""
    C = Checks(a, b, A, B, X, Y, D)
    truth = _satisfy(2*C.u*C.v, clauses(C))
    if truth is None:
        return None

    def order(side):
        return tuple(sum(truth[(side*C.u+i)*C.v:(side*C.u+i+1)*C.v])
                     for i in range(C.u))

    L, R = order(0), order(1)
    if not C.test(L, R):
        raise ArithmeticError("inconsistent implication assignment")
    return L, R


def accepts(a, b, A, B, X, Y, D, L, R):
    """Check the supplied shuffles L and R against all inequalities."""
    return Checks(a, b, A, B, X, Y, D).test(L, R)


def word(A, B, shuffle):
    """Encode a physical row list. B phase q becomes ~q, or -1-q."""
    out = []
    j = 0
    for p, count in zip(A, shuffle):
        out.extend(~q for q in B[j:count])
        out.append(p)
        j = count
    out.extend(~q for q in B[j:])
    return tuple(out)


def spans(a, b, A, B, X, Y, D, L, R):
    """Construct constant cross sections without expanding any length."""
    from comparable_rows import comparable_spans
    from opposed_rows import opposed_spans
    if not accepts(a, b, A, B, X, Y, D, L, R):
        return None
    method = (comparable_spans if (X[0]-Y[0])*(X[1]-Y[1]) >= 0
              else opposed_spans)
    result = method(a, b, D, word(A, B, L), word(A, B, R), X, Y)
    if result is None:
        raise ArithmeticError("compressed reconstruction failed")
    return result


def rows(a, b, A, B, X, Y, D, L, R):
    """Explicitly construct D column words. Call only on numerical boards."""
    from comparable_rows import comparable_rows
    from opposed_rows import opposed_rows, check_columns
    if not accepts(a, b, A, B, X, Y, D, L, R):
        return None
    method = (comparable_rows if (X[0]-Y[0])*(X[1]-Y[1]) >= 0
              else opposed_rows)
    args = a, b, D, word(A, B, L), word(A, B, R), X, Y
    columns = method(*args)
    if columns is None or not check_columns(*args, columns):
        raise ArithmeticError("constructive replay failed")
    return columns


if __name__ == "__main__":
    problem = 3, 4, (0,), (1, 2), (0, 1), (1, 1), 12
    orders = (2,), (0,)
    print("Figure 1 compatible:", accepts(*problem, *orders))
    print("One pair of compatible shuffles:", solve(*problem))
    columns = rows(*problem, *orders)
    print("Figure 1 at columns 0, 4 and 8:", columns[::4])
    huge = (1 << 4096) + 1
    print("Same ranks at a 4097-bit duration:", solve(*problem[:-1], huge))
