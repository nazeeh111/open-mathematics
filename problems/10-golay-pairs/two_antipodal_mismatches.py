"""Exact two-site antipodal-defect fold candidates for an odd half-length."""
from argparse import ArgumentParser
from even_factors import factors_squarefree, quotient
from golay_support import inverse, product, remainder, star


def prepare(m):
    if m<3 or m%2==0:
        raise ValueError('half-length must be odd and exceed one')
    modulus=(1<<m)|1
    factors=set(factors_squarefree(modulus))
    result=[]
    while factors:
        f=min(factors)
        factors.remove(f)
        reciprocal=star(f,f.bit_length())
        if f==reciprocal:
            result.append((f,0,0))
            continue
        factors.remove(reciprocal)
        tags=[]
        for atom in (f,reciprocal):
            q=quotient(modulus,atom)
            tags.append(product(q,inverse(remainder(q,atom),atom)))
        result.append((f,*tags))
    return result


def candidate_masks(m,j,atoms):
    if not 0<j<=m//2:raise ValueError('invalid displacement')
    modulus=(1<<m)|1
    q=1<<j
    c=q|(1<<(m-j))
    x=q
    toggles=[]
    for f,tag,rev_tag in atoms:
        if not remainder(c,f):
            continue
        if not tag:
            return
        x ^= remainder(product(rev_tag,c),modulus)
        toggles.append(remainder(product(tag^rev_tag,c),modulus))
    for k in range(1<<len(toggles)):
        if k:x ^= toggles[(k&-k).bit_length()-1]
        yield remainder(x<<(m//2),modulus)


def check_small(m):
    atoms=prepare(m); modulus=(1<<m)|1
    found={}
    for k in range(1<<(m//2)):
        x=1
        for j in range(1,m//2+1):
            if (k>>(j-1))&1:x|=(1<<j)|(1<<(m-j))
        y=inverse(x,modulus)
        if y is not None and (x^y).bit_count()==2:
            c=x^y
            found.setdefault((c&-c).bit_length()-1,set()).add(remainder(x<<(m//2),modulus))
    for j in range(1,m//2+1):
        assert set(candidate_masks(m,j,atoms))==found.get(j,set())


if __name__=='__main__':
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('m',type=int)
    parser.add_argument('--control',action='store_true')
    args=parser.parse_args()
    if args.control:
        if args.m>27:parser.error('direct small control supports m<=27')
        check_small(args.m)
    else:
        atoms=prepare(args.m)
        for j in range(1,args.m//2+1):
            for fold in candidate_masks(args.m,j,atoms):
                print(format(fold,'x'))
