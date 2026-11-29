"""Necessary L-space surgery staircases and a cyclic Reidemeister torsion test.

Input torsion samples are exponents j and the nonzero value tau(z^j) in F_p
for a *single* cell basis/orientation, consistently used at all j.
"""
import argparse
from math import comb


def drop_sets(start=0, count=8, total=82):
    if count == 0:
        if total == 0:
            yield ()
        return
    for d in range(start,34):
        # Strictly increasing remaining entries have sum at least
        # (d+1)+...+(d+count-1).
        if count*d + comb(count,2) > total:
            break
        for tail in drop_sets(d+1,count-1,total-d):
            yield (d,*tail)


def poly(drops):
    # t_i=V_i is the torsion coefficient for nonnegative i.
    # a_i=t_(i-1)-2 t_i+t_(i+1)=1_D(i-1)-1_D(i), i>=1.
    drops=set(drops)
    pos=[int(i-1 in drops)-int(i in drops) for i in range(1,max(drops)+2)]
    return [1-2*sum(pos),*pos]


def compare(p,z,samples):
    assert pow(z,67,p)==1 and z%p!=1
    assert all(0<j<67 and y%p for j,y in samples.items())
    # Eliminate the unit by comparing every sampled value to the value
    # predicted by the same unit at all characters. For speed, choose two
    # samples first and precompute a dictionary of compatible units.
    powers={j:pow(z,j,p) for j in range(67)}
    first=next(iter(samples))
    units={(sign*pow(z,k*first,p))%p:(sign,k)
           for sign in (1,-1) for k in range(67)}
    weights={i:[1]+[(powers[(i*j)%67]+powers[(-i*j)%67])%p
                        for j in range(1,35)] for i in range(1,34)}
    inverse_dens={i:pow((1-powers[i])*(1-powers[67-i]),-1,p) for i in range(1,34)}
    matches=[]
    for drops in drop_sets():
        coeffs=poly(drops)
        # Delta and |1-z^u|^2 are conjugation-invariant. Only u modulo ± matters.
        values={}
        for i in range(1,34):
            values[i]=sum(c*w for c,w in zip(coeffs,weights[i]))*inverse_dens[i]%p
        def expected(i):
            i=i%67
            return values[min(i,67-i)]
        for u in range(1,34):
            y=expected(first*u)
            if not y:
                continue
            unit=units.get(samples[first]*pow(y,-1,p)%p)
            if unit is None:
                continue
            sign,k=unit
            if all((sign*powers[k*j%67]*expected(j*u)-s)%p==0
                   for j,s in samples.items()):
                matches.append((drops,u,sign,k))
    return matches


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--prime',type=int,default=269)
    parser.add_argument('--root',type=int,default=16)
    parser.add_argument('samples',nargs='*',help='j=value in F_p')
    args=parser.parse_args()
    if args.samples:
        samples=dict(tuple(map(int,s.split('='))) for s in args.samples)
        matches=compare(args.prime,args.root,samples)
        print('Compatible staircases and markings:',len(matches))
        for match in matches:
            print(match)
    else:
        ds=list(drop_sets())
        print('Drop sets:',len(ds))
        for d in ds:
            a=poly(d)
            assert sum(i*i*c for i,c in enumerate(a))==172
            assert sum(i*c for i,c in enumerate(a))==8
            nonzero=[c for c in reversed(a) if c]
            assert nonzero==[(-1)**i for i in range(len(nonzero))]
