"""Construct five invariant representatives of the same Heisenberg character."""
from oracle import Basis
from heisenberg_parity import correction
from sylow import I, table


def main():
    basis = Basis()
    planes = set()
    for h in {h for _, h in basis.group}:
        if h != I and table[h][h] == I:
            planes.add(frozenset(table[h][v] ^ v for v in range(256)))
    assert len(planes) == 5
    ordinary = [[correction(v, table[h][s[0]]) for s in basis.gens]
                for v,h in basis.group]
    for plane in planes:
        assert len(plane) == 16
        assert all(correction(v,w) == 0 for v in plane for w in plane)
        gauge = [None] * len(basis.group)
        orbits = []
        for i,(v,h) in enumerate(basis.group):
            if gauge[i] is not None:
                continue
            orbit = []
            for b in plane:
                j = basis.ids[v ^ b,h]
                assert gauge[j] is None
                gauge[j] = correction(b,v)
                orbit.append(j)
            orbits.append(orbit)
        assert len(orbits) == 960
        for orbit in orbits:
            for column in range(3):
                weights = {ordinary[i][column] ^ gauge[i] ^ gauge[basis.next[i][column]]
                           for i in orbit}
                assert len(weights) == 1
    print("All 46,080 positive edges checked for each of five order-16 planes.")
    print("Each invariant edge weighting differs from the Heisenberg weighting by a vertex coboundary.")


if __name__ == "__main__":
    main()
