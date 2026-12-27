"""Direct spanning-complement and de Rham calculations over F5, no transverse tests."""

from itertools import product

from check_algebra import deriv, form, monpowers, pivot_basis, small_rank, times


def central(E, d):
    n = len(E[0])
    one = {(0,) * n: 1}
    powers = [monpowers(v) for v in E]

    def gen():
        for u in product(range(4), repeat=len(E)):
            if sum(u) != d:
                continue
            if small_rank([v for v, m in zip(E, u) if m < 3]) < n:
                continue
            poly = one
            for i, m in enumerate(u):
                poly = times(poly, powers[i][m])
            yield poly

    return pivot_basis(gen())


def cohomology(E, w, j):
    n = len(E[0])
    spaces = [central(E, w - i) for i in (j - 1, j)]

    def d_rank(r, polys):
        return len(
            pivot_basis(
                deriv(form(f, mask))
                for f in polys
                for mask in range(2**n)
                if mask.bit_count() == r
            )
        )

    incoming, outgoing = (d_rank(i, P) for i, P in zip((j - 1, j), spaces))
    dim = len(spaces[1]) * sum(mask.bit_count() == j for mask in range(2**n))
    return (dim, incoming, outgoing, dim - incoming - outgoing)


if __name__ == "__main__":
    for n in [3, 4]:
        I = [tuple(int(i == j) for j in range(n)) for i in range(n)]
        E = I + [(1,) * n]
        if n == 4:
            E += [(1, 1, 0, 0)]
        print(n, E, "H3(10)", cohomology(E, 10, 3), flush=True)
