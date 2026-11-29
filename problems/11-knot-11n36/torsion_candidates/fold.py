"""Test the complete torsion spectrum against all L-space knot Alexander shapes."""
from ast import literal_eval
import argparse


def candidates(p,z,values):
    # All possible surgery markings u, modulo simultaneous inversion. Unit
    # ±z^(j*k) shifts/refects the inverse transform and is tested below.
    assert len(values)==66 and z!=1 and pow(z,67,p)==1
    powers=[pow(z,i,p) for i in range(67)]
    inv=pow(67,-1,p)
    for u in range(1,34):
        # Use j/u as original input exponent to evaluate Delta at z^j.
        m=pow(u,-1,67)
        f=[0]+[values[(j*m)%67-1]*(1-powers[j])*(1-powers[-j])%p
               for j in range(1,67)]
        base=[sum(f[j]*powers[-(j*i)%67] for j in range(1,67))*inv%p
              for i in range(67)]
        for k in range(67):
            for sign in (1,-1):
                folded=[(inv+sign*base[(i-k)%67])%p for i in range(67)]
                folded=[a-p if 2*a>p else a for a in folded]
                if any(folded[i]!=folded[-i] for i in range(1,34)):
                    continue
                # g≤34, so only residues ±33 can represent two coefficients.
                for end in (0,1):
                    coeffs=folded[:34]+[end]
                    coeffs[33]-=end
                    while coeffs and coeffs[-1]==0:
                        coeffs.pop()
                    if not coeffs or coeffs[-1]!=1:
                        continue
                    nz=[x for x in reversed(coeffs) if x]
                    if nz != [(-1)**i for i in range(len(nz))]:
                        continue
                    if coeffs[0]+2*sum(coeffs[1:])!=1:
                        continue
                    yield u,k,sign,coeffs


if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('file',help='Python literal (root, 66 torsion values)')
    cli.add_argument('--prime',type=int,default=269)
    args=cli.parse_args()
    with open(args.file) as stream:
        z,ys=literal_eval(stream.read())
    ms=list(candidates(args.prime,z,ys))
    print('Possible L-space Alexander polynomials, with markings:',len(ms))
    for x in ms:
        print(x)
