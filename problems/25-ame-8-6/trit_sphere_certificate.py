"""Check the physical cut spectra and independently recompute all 35 purities."""
from fractions import Fraction
from itertools import combinations,product
from pathlib import Path
import numpy as np
from trit_certificate import audit_table,norm
from trit_six import logical_supports


def pauli_purities(z, n):
    """Trace the logical Weyls against the qubit coefficient array exactly."""
    labels=np.array(list(product(range(3),repeat=2)))
    supports=logical_supports()
    values=[]
    for side in combinations(range(8),4):
        if side[0] != 0:
            continue
        mask=sum(1<<i for i in side)
        other=tuple(i for i in range(8) if i not in side)
        order=side+other+(8,9)
        x=z.reshape((2,)*8+(9,2)).transpose(order).reshape(16,16,9,2)
        xa=x[:,:,:,0].reshape(16,144)
        xb=x[:,:,:,1].reshape(16,144)
        total=0
        count=0
        for label, physical in supports.items():
            if not any(m & ~mask == 0 for m in physical):
                continue
            count+=1
            source=(labels-label[2:])%3
            y=x[:,:,source@[3,1],:]
            exponent=(-source@np.array(label[:2]))%3
            ya,yb=y[:,:,:,0].copy(),y[:,:,:,1].copy()
            for j,p in enumerate(exponent):
                a,b=y[:,:,j,0],y[:,:,j,1]
                if p==1:
                    ya[:,:,j],yb[:,:,j]=-b,a-b
                if p==2:
                    ya[:,:,j],yb[:,:,j]=b-a,-a
            ya,yb=ya.reshape(16,144),yb.reshape(16,144)
            # (a+bω) times the conjugate of (c+dω).
            m0=ya@xa.T+yb@xb.T-ya@xb.T
            m1=yb@xa.T-ya@xb.T
            total+=norm(m0,m1)
        assert count==9
        values.append(Fraction(total,81*n*n))
    return values


def verify(path):
    n,physical=audit_table(path)
    z=np.loadtxt(path,dtype=np.int64).reshape(256,9,2)
    assert n==norm(z[:,:,0],z[:,:,1])
    assert physical==pauli_purities(z,n)
    assert min(physical)>Fraction(1,1296)
    print('N',n,'cut pairs',len(physical),'ranks 1296; min',min(physical),
          'max',max(physical),'worst effective rank',float(1/max(physical)))
    assert n == 9000680 and max(physical) == Fraction(67215762701,57561328749600)
    assert max(physical) < Fraction(1,856)
    return n,max(physical)

if __name__=='__main__':
    verify(Path(__file__).with_name('trit_sphere_coefficients.txt'))
