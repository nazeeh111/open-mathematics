"""Build a full-spark integer array of prescribed exact maximum minor.

All files use rows for measurement vectors. Columns of the mathematical
construction appear as rows here. Run audit.py separately on the result.
The proof in the paper guarantees suitable parameters at fixed rank
for all sufficiently large heights. For small inputs search may fail.
"""
import argparse
import json
from math import isqrt, prod
from pathlib import Path


def require(test,reason):
    if not test:
        raise ValueError(reason)


def iroot(x,r):
    lo,hi = 0,x+1
    while hi-lo>1:
        mid = (lo+hi)//2
        if mid**r<=x:
            lo = mid
        else:
            hi = mid
    return lo


def digits(rank,height,base):
    out = [0]*rank
    for i in range(rank-1,0,-1):
        height,out[i] = divmod(height,base)
    out[0] = height
    return out


def is_prime(p):
    return p>=2 and all(p%j for j in range(2,isqrt(p)+1))


def prefix(d,q):
    # Coordinates of adj(B) e_r, without the normalization by det(B).
    y = [1]
    t = 0
    for v in d[:-1]:
        t = q*t+v
        y.append(t)
    return y


def anchors(d,q):
    r = len(d)
    return [d]+[[q*int(i==j)-int(i==j-1) for i in range(r)] for j in range(1,r)]


def centered(v,p):
    return (v+p//2)%p-p//2


def lifted(b,q,p):
    """Images of labels r+1,...,p-1 and infinity via interpolation."""
    r = len(b)
    coeff = prefix(b[0],q)
    weights = [t*pow(prod(r-j for j in range(r) if j!=i),-1,p)%p
               for i,t in enumerate(coeff)]
    for label in range(r+1,p+1):
        # p stands for infinity, i.e. the leading coefficient.
        w = [u*(1 if label==p else prod(label-j for j in range(r) if j!=i))%p
             for i,u in enumerate(weights)]
        x = [sum(y*t for y,t in zip(c,w,strict=True))%p for c in zip(*b)]
        require(x[0]%p!=0,"unexpected extra root of the first coordinate")
        inv = pow(x[0],-1,p)
        yield [centered(t*inv,p) for t in x]


def magnitude(d,q,x):
    """Squared Euclidean norm in anchor coordinates times height squared."""
    r = len(d)
    z = [0]*r
    height = sum(t*q**(r-1-i) for i,t in enumerate(d))
    z[0] = sum(t*q**(r-1-i) for i,t in enumerate(x))
    for i in range(1,r):
        z[i] = d[i-1]*z[0]+(q*z[i-1] if i>1 else 0)-height*x[i-1]
    return sum(t*t for t in z)


def attempt(rank,height,q,p):
    require(type(rank) is int and rank>=2 and type(height) is int and height>0,"rank and height")
    require(type(q) is int and q>=2 and type(p) is int and p>rank and is_prime(p),"parameters")
    d = digits(rank,height,q)
    require(d[0]>0 and height%p!=0 and all(t%p for t in prefix(d,q)),"prime or anchor")
    b = anchors(d,q)
    extra = [[0]*(rank-1)+[1],*lifted(b,q,p)]
    require(len(extra)+rank==p+1,"size")
    require(all(magnitude(d,q,x)<height**2 for x in extra),"anchor norm")
    return {"format":"full-spark-height-v1","rank":rank,"height":height,
            "base":q,"prime":p,"rows":b+extra}


def parameters(rank,height):
    """Sufficient choices from the proof, trying larger primes first."""
    require(type(rank) is int and rank>=2 and type(height) is int and height>0,"rank and height")
    L = isqrt(256*rank-1)+1
    q = iroot(height//L,rank-1)
    require(q>=2,"height too small for default parameters")
    d = digits(rank,height,q)
    bad = height*prod(prefix(d,q))
    for p in range(isqrt(q*q//(16*rank)),rank,-1):
        if bad%p and is_prime(p):
            return q,p
    raise ValueError("no prime for default parameters. Supply a checked base and prime.")


def save(path,record):
    data = json.dumps(record,indent=2)+"\n"
    if path.exists():
        require(path.read_text()==data,"refusing to overwrite a different result")
        return
    path.parent.mkdir(parents=True,exist_ok=True)
    with path.open("x") as f:
        f.write(data)


if __name__=="__main__":
    arg = argparse.ArgumentParser(description=__doc__)
    arg.add_argument("rank",type=int)
    arg.add_argument("height",type=int)
    arg.add_argument("destination",type=Path)
    arg.add_argument("--base",type=int)
    arg.add_argument("--prime",type=int)
    a = arg.parse_args()
    require((a.base is None)==(a.prime is None),"supply both base and prime")
    q,p = parameters(a.rank,a.height) if a.base is None else (a.base,a.prime)
    x = attempt(a.rank,a.height,q,p)
    save(a.destination,x)
    print(f"{p+1} rows, rank {a.rank}, exact height {a.height}, base {q}, prime {p}")
