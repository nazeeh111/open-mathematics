"""Rebuild the band, and compute the reduced Alexander matrix from its PD."""
from functools import cache
from importlib.metadata import version
from spherogram import Link
from spherogram.links.bands.core import Band, add_one_band, normalize_crossing_labels
import regina

PD = [(6,10,7,9), (8,4,9,3), (2,8,3,7), (5,14,6,15),
      (15,4,16,5), (1,18,2,19), (25,12,26,13), (13,22,14,23),
      (23,16,24,17), (17,24,18,25), (21,27,22,26), (27,21,0,20),
      (10,20,11,19), (11,0,12,1)]


def alexander(pd):
    """Columns index Wirtinger arcs by increasing outgoing under-strand."""
    n = len(pd)
    starts = sorted(row[2] for row in pd)
    def arc(e):
        return sum(start <= e for start in starts) % n

    # Matrix entries are (constant, linear coefficient).
    matrix = []
    for a,b,c,d in pd:
        assert (a+1) % (2*n) == c
        assert arc(b) == arc(d)
        i,j,k = arc(a),arc(c),arc(b)
        row = [[0,0] for _ in range(n)]
        if (b+1) % (2*n) == d:
            i,j = j,i
        else:
            assert (d+1) % (2*n) == b
        for col,constant,linear in [(i,0,1),(j,-1,0),(k,1,-1)]:
            row[col][0] += constant
            row[col][1] += linear
        matrix.append(row[:-1])

    @cache
    def det(cols):
        if not cols:
            return [1]
        row = matrix[len(cols)-1]
        result = [0]*(len(cols)+1)
        for j,col in enumerate(cols):
            a,b = row[col]
            if a or b:
                sign = (-1)**(len(cols)-1+j)
                for i,x in enumerate(det(cols[:j]+cols[j+1:])):
                    result[i] += sign*a*x
                    result[i+1] += sign*b*x
        return result
    return matrix[:-1], det(tuple(range(n-1)))


def main():
    print("spherogram",version("spherogram"),"regina",regina.versionString())
    knot = Link("K11n36")
    normalize_crossing_labels(knot)
    band = Band([(6,1),(10,0),(10,1)], [False], -1)
    target = add_one_band(knot,band)
    assert target.is_planar() and len(target.link_components) == 1
    assert target.PD_code() == PD
    link = regina.Link.fromPD(target.PD_code(min_strand_index=1))
    assert str(link.alexander()) == "1"
    _, coeffs = alexander(PD)
    assert [abs(c) for c in coeffs if c] == [1]
    # Compare knot diagrams only through Reidemeister moves. Signatures here
    # permit reflection, which preserves both kinds of sliceness.
    conway = regina.Link.fromPD(Link("K11n34").PD_code(min_strand_index=1))
    link.simplifyExhaustive(0,1)
    link.simplifyExhaustive(1,1)
    assert link.size() == 11
    assert link.rewrite(1,1,lambda sig,diagram:
        diagram.size() == 11 and diagram.sig() == conway.sig())
    print("Reidemeister identification with Conway up to mirror: verified")
    print("Reduced determinant, coefficients in increasing degree:",coeffs)
    print("Regina normalized Alexander polynomial:",link.alexander())


if __name__ == "__main__":
    main()
