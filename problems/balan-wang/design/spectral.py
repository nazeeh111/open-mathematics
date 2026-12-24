"""Closed-form designs for arbitrary redundancy. NumPy produces approximate rows.

Theorems and notation are in positive.tex. The two-extra-row score can also be
bracketed exactly using two_extra.py without generating the frame numerically.
"""
import argparse
import numpy as np


def weights(n,m,method):
    if not 2<=m<n:
        raise ValueError('need 2 <= m < n')
    f=np.arange(m)-(m-1)/2
    if method=='equal':
        return np.full(m,1./m)
    if method=='gaussian':
        variance=n*np.tan(np.pi*m/(2*n))/(2*np.pi)
        w=np.exp(-f*f/(2*variance))
    elif method=='two':
        if n!=m+2:
            raise ValueError('two extra rows required')
        s=np.sin(np.pi/(2*n))
        w=1.+(1/s-2*s)/(2*s*s)*np.cos(np.pi*f/n)
    else:
        raise ValueError('unknown weighting method')
    if not np.all(w>0):
        raise ArithmeticError('Fourier weights underflowed, use higher precision')
    return w/w.sum()


def frame(n,m,method):
    w=weights(n,m,method)
    pairs=[]
    if m%2:
        pairs.append(np.full(n,np.sqrt(w[m//2])))
    for l in range((m+1)//2,m):
        t=np.arange(n)*(2*np.pi/n)*(l-(m-1)/2)
        pairs.extend((np.sqrt(2*w[l])*np.cos(t),np.sqrt(2*w[l])*np.sin(t)))
    return np.column_stack(pairs)


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('n',type=int)
    parser.add_argument('m',type=int)
    parser.add_argument('method',choices=('equal','gaussian','two'))
    args=parser.parse_args()
    a=frame(args.n,args.m,args.method)
    import sys
    np.savetxt(sys.stdout,a,delimiter=',',fmt='%.17g')
