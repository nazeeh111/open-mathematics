"""Test rational second-order deformations after fixing the orbit coordinates."""
import json
import sys
from fractions import Fraction
from itertools import combinations_with_replacement, product
from pathlib import Path

import numpy as np

sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from local_rank import plus, pack, mod3


def jacobian(terms):
    # Each row is one tensor coefficient; three blocks of 16 variables per term.
    for i,j,k in product(range(16), repeat=3):
        first = second = 0
        for t,(a,b,c) in enumerate(terms):
            for pos,val in ((i,b[j]*c[k]),(16+j,a[i]*c[k]),(32+k,a[i]*b[j])):
                bit = 1 << (48*t+pos)
                if val%3 == 1:
                    first |= bit
                elif val%3 == 2:
                    second |= bit
        yield first,second


def pivot_rows(rows):
    basis = {}
    choices = {}
    for i,row in enumerate(rows):
        while row[0] | row[1]:
            p = (row[0] | row[1]).bit_length()-1
            if row[1] >> p:
                row = row[::-1]
            if p not in basis:
                basis[p] = row
                choices[p] = i
                break
            row = plus(row,basis[p][::-1])
    return choices


def orbit_vectors(f):
    for r in range(48):
        for a in (0,1):
            h = np.zeros_like(f)
            h[r,a] = f[r,a]
            h[r,2] = -f[r,2]
            yield h
    # Use tr(ABC), so the stored third matrix first has to be transposed.
    m = f.reshape(48,3,4,4).copy()
    m[:,2] = m[:,2].transpose(0,2,1)
    for a in range(3):
        for i in range(4):
            for j in range(4):
                gen = np.zeros((4,4),dtype=f.dtype)
                gen[i,j] = 1
                h = np.zeros_like(m)
                h[:,a] = -gen@m[:,a]
                h[:,(a-1)%3] = m[:,(a-1)%3]@gen
                h[:,2] = h[:,2].transpose(0,2,1)
                yield h.reshape(f.shape)


def jacobian_dense(f):
    out = np.zeros((4096,2304))
    for r,(u,v,w) in enumerate(f):
        for i in range(16):
            out[:,48*r+i].reshape(16,16,16)[i,:,:] = np.outer(v,w)
            out[:,48*r+16+i].reshape(16,16,16)[:,i,:] = np.outer(u,w)
            out[:,48*r+32+i].reshape(16,16,16)[:,:,i] = np.outer(u,v)
    return out


def tensor(a,b,c):
    return (a.T@(b[:,:,None]*c[:,None,:]).reshape(48,256)).ravel()


def main():
    root = Path(__file__).resolve().parents[1]
    raw = json.loads((root/'baseline48.json').read_text())
    fm = np.array([[[mod3(x) for x in v] for v in t] for t in raw])
    gauge = list(pivot_rows(pack(v.ravel().tolist()) for v in orbit_vectors(fm)))
    frozen = sum(1<<i for i in gauge)
    selection = pivot_rows((u & ~frozen,v & ~frozen) for u,v in jacobian(fm.tolist()))
    cols,rows = list(selection),list(selection.values())
    free = sorted(set(range(2304))-set(gauge)-set(cols))
    assert (len(gauge),len(cols),len(free)) == (141,2153,10)
    f = np.array([[[int(8*Fraction(x)) for x in row] for row in t] for t in raw])
    J = jacobian_dense(f)
    minor = J[np.ix_(rows,cols)]
    numerical = np.linalg.solve(minor,-J[np.ix_(rows,free)])
    H = np.zeros((2304,len(free)),dtype=np.int64)
    H[free] = 16*np.eye(len(free),dtype=np.int64)
    H[cols] = np.rint(16*numerical).astype(np.int64)
    Jint = J.astype(np.int64)
    # Exact integer contractions certify the numerically reconstructed columns.
    assert int(np.max(np.abs(H)))*int(np.max(np.abs(f)))**2*144 < 2**60
    h = H.T.reshape(10,48,3,16).transpose(0,2,1,3)
    a,b,c = f.transpose(1,0,2)
    def linear(x,y,z):
        return tensor(x,b,c)+tensor(a,y,c)+tensor(a,b,z)
    assert all(not np.any(linear(*v)) for v in h)
    assert int(np.max(np.abs(H)))**2*int(np.max(np.abs(f)))*48*3*6 < 2**60
    def quad(x,y,z):
        return tensor(x,y,c)+tensor(x,b,z)+tensor(a,y,z)
    diag = [quad(*v) for v in h]
    q = np.stack([diag[i] if i==j else quad(*(h[i]+h[j]))-diag[i]-diag[j]
                  for i,j in combinations_with_replacement(range(10),2)],axis=1)
    fit = np.linalg.solve(minor,-q[rows].astype(float))
    print('Numerical full residual:',np.max(np.abs(J[:,cols]@fit+q)),flush=True)
    for denom in (1,2,4,8,16,32,64,128,256,512,1024,2048,4096):
        g = np.rint(denom*fit).astype(np.int64)
        # Entries are small enough that all summands fit in signed 64-bit.
        assert int(np.max(np.abs(Jint)))*len(cols)*int(np.max(np.abs(g))) < 2**60
        assert int(np.max(np.abs(q)))*denom < 2**60
        bound = int(np.max(np.abs(Jint)))*len(cols)*int(np.max(np.abs(g)))
        assert bound + int(np.max(np.abs(q)))*denom < 2**53
        if not np.any(J[:,cols]@g+q*denom):
            print('All 55 quadratic coefficient vectors lifted; denominator',denom)
            coefficients = np.zeros((55,2304),dtype=np.int64)
            coefficients[:,cols] = g.T
            assert all(not np.any(linear(*x)+denom*rhs) for x,rhs in
                       zip(coefficients.reshape(55,48,3,16).transpose(0,2,1,3),q.T))
            from rays import test_rays
            test_rays(f, H.T, coefficients, denom)
            return
    raise ValueError('Exact reconstruction failed')


if __name__ == '__main__':
    main()
