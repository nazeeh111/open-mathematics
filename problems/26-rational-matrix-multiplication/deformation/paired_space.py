"""Check the paired factor spaces of the Li–Wang–Hu family over Q."""
from itertools import product
from fractions import Fraction
from laurent import load


def insert(row, basis):
    sparse = {i:Fraction(x) for i,x in enumerate(row) if x}
    while sparse:
        pivot = min(sparse)
        coeff = sparse[pivot]
        if pivot not in basis:
            basis[pivot] = {i:x/coeff for i,x in sparse.items()}
            return True
        for i,x in basis[pivot].items():
            value = sparse.get(i,0)-coeff*x
            if value:
                sparse[i] = value
            else:
                sparse.pop(i,None)
    return False


def main():
    basis = {}
    constants = []
    first_forms = set()
    for u,v,w in load():
        assert set(u) == {0}
        pivot = next(x for x in u[0] if x)
        first_forms.add(tuple(Fraction(x,pivot) for x in u[0]))
        for (i,b),(j,c) in product(v.items(),w.items()):
            row = [x*y for x in b for y in c]
            if (i,j) == (0,0):
                constants.append(row)
            else:
                insert(row,basis)
    assert len(first_forms) == 48
    size = len(basis)
    assert len(constants) == 48
    assert all(insert(row,basis) for row in constants)
    print('Mixed coefficient span:',size,'; dimension after 48 constant products:',len(basis))


if __name__=='__main__':
    main()
