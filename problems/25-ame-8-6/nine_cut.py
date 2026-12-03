"""Verify a single obstructed cut after each one-site measurement."""
from itertools import combinations
from pathlib import Path
import numpy as np
from nine_projection_direct import matrices, row, amplitudes

MASKS = [298, 105, 449, 177, 325, 389, 169, 325, 169]


def echelon(rows):
    basis = {}
    for r in rows:
        r = np.array(r, dtype=np.int64) % 7
        for p in sorted(basis):
            r = (r-r[p]*basis[p]) % 7
        nz = np.flatnonzero(r)
        if len(nz):
            p = int(nz[0])
            basis[p] = (r*pow(int(r[p]),-1,7)) % 7
    return basis


def kernel(basis, width):
    for f in sorted(set(range(width))-basis.keys()):
        v = np.zeros(width, dtype=np.int64)
        v[f] = 1
        for p in sorted(basis,reverse=True):
            v[p] = (-basis[p]@v) % 7
        yield v


def exact_second_solution(site, internal, u, v, data):
    # H is the bit-zero projector times I_3, except on site 7 where H = X times I_3.
    a = np.arange(6 if site==7 else 3)
    b = (a+3)%6 if site==7 else a
    exterior = sorted(set(range(9))-set(internal)-{site})
    labels = np.empty((9,len(a),1296), dtype=np.int32)
    for i,k in enumerate(exterior):
        labels[k] = (np.arange(1296)//6**i)%6
    labels[site] = a[:,None]
    labels[internal] = np.array(u)[:,None,None]
    ket = amplitudes(labels,*data)
    labels[site] = b[:,None]
    labels[internal] = np.array(v)[:,None,None]
    bra = amplitudes(labels,*data)
    counts = np.bincount(((ket-bra)%6).ravel(), minlength=6)
    return counts @ np.array([1,0,-1,-1,0,1]) == 0 and counts @ np.array([0,1,1,0,-1,-1]) == 0


def cubic_rank(H):
    # Coefficients of a and b in the pencil aI+bH.
    I = np.eye(6, dtype=np.int64)
    H = H.reshape(6,6)
    rows = []
    for i,k in combinations(range(6),2):
        for j,l in combinations(range(6),2):
            aa = I[i,j]*I[k,l] - I[i,l]*I[k,j]
            ab = I[i,j]*H[k,l] + H[i,j]*I[k,l] - I[i,l]*H[k,j] - H[i,l]*I[k,j]
            bb = H[i,j]*H[k,l] - H[i,l]*H[k,j]
            rows.extend(((aa,ab,bb,0),(0,aa,ab,bb)))
    return len(echelon(rows))


def main():
    groups = [[] for _ in MASKS]
    data = matrices()
    source = Path(__file__).with_name('nine_cut_rows.txt')
    for line in source.read_text().splitlines():
        site,*fields = map(int,line.split())
        internal, u, v = fields[:4], fields[4:8], fields[8:]
        assert len(u)==len(v)==4 and u!=v
        assert len(set(internal+[site]))==5
        assert all(0<=i<9 for i in internal+[site])
        assert all(0<=i<6 for i in u+v)
        mask = sum(1<<i for i in internal)
        assert mask in (MASKS[site],511^(1<<site)^MASKS[site])
        if site in (0,1,2,3,4,7):
            assert exact_second_solution(site, internal, u, v, data)
        groups[site].append(row(site, internal, u, v, data))
    eye = np.eye(6, dtype=np.int64).ravel()
    for site,rows in enumerate(groups):
        basis = echelon(rows)
        assert all((r@eye)%7==0 for r in basis.values())
        assert len(basis) in (34,35)
        least = 6
        if len(basis)==34:
            H = next(v for v in kernel(basis,36) if not np.array_equal(v,v[0]*eye%7))
            assert cubic_rank(H)==4
            least = min(len(echelon((H+t*eye).reshape(6,6))) for t in range(7))
        print(site,MASKS[site],len(basis),least,flush=True)
        assert least>=2


if __name__ == '__main__':
    main()
