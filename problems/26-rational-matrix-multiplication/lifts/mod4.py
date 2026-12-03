"""Test for an unrestricted modulo-four lift of each binary scheme."""
import itertools
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
NAMES = ('AT47', 'KM47', 'C3', 'C4', 'C5')


def indices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length()-1
        mask ^= bit


def linear_system(terms):
    rows = [0]*4096
    counts = [0]*4096
    for r, triple in enumerate(terms):
        supports = [list(indices(mask)) for mask in triple]
        for i,j,k in itertools.product(*supports):
            counts[256*i+16*j+k] += 1
        for axis in range(3):
            inputs = supports.copy()
            inputs[axis] = range(16)
            for i,j,k in itertools.product(*inputs):
                variable = 48*r+16*axis+(i,j,k)[axis]
                rows[256*i+16*j+k] |= 1 << variable
    rhs = []
    for p,count in enumerate(counts):
        i,j,k = p//256, p//16%16, p%16
        target = int(i%4 == j//4 and j%4 == k//4 and k%4 == i//4)
        assert (target-count)%2 == 0, (p,target,count)
        rhs.append(((target-count)//2)%2)
    return rows,rhs


def contradiction(rows, rhs):
    basis = {}
    for i,(row,b) in enumerate(zip(rows,rhs)):
        proof = 1 << i
        while row:
            pivot = row.bit_length()-1
            if pivot not in basis:
                basis[pivot] = row,b,proof
                break
            old,c,mask = basis[pivot]
            row ^= old
            b ^= c
            proof ^= mask
        else:
            if b:
                return list(indices(proof))
    return None


def verify(rows, rhs, certificate):
    left = right = 0
    for p in certificate:
        left ^= rows[p]
        right ^= rhs[p]
    assert left == 0 and right == 1


def main():
    data = [[int(x,16) for x in l.split()] for l in (HERE/'binary.txt').read_text().splitlines()]
    assert len(data)==47 and all(len(row)==15 for row in data)
    results = {}
    for t,name in enumerate(NAMES):
        rows,rhs = linear_system([row[3*t:3*t+3] for row in data])
        certificate = contradiction(rows,rhs)
        if certificate is None:
            raise RuntimeError(f'{name} admits a mod-4 lift; solve and continue lifting')
        verify(rows,rhs,certificate)
        results[name] = certificate
        print(name,len(certificate),'equations give 0 = 1')
    return results


if __name__ == '__main__':
    computed = main()
    path = HERE/'certificates.json'
    if path.exists():
        assert json.loads(path.read_text()) == computed
    else:
        path.write_text(json.dumps(computed,separators=(',',':'))+'\n')
