"""An exact one-parameter example. All inequalities are polynomial on t >= 100."""
from itertools import combinations,permutations
import argparse
import json


def require(ok,reason):
    if not ok:
        raise ValueError(reason)


def example(t):
    return {"rows":[[1,0,0,0],[0,1,0,0],[0,0,1,0],
                    [t,t,t,1],[0,0,0,1],[t,2*t,1,3*t],[1,5,7,11]]}


# Tuples of coefficients in ascending degree of s=t-100.
def add(a,b):
    return tuple((a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0)
                 for i in range(max(len(a),len(b))))


def mul(*factors):
    a = (1,)
    for b in factors:
        z = [0]*(len(a)+len(b)-1)
        for i,x in enumerate(a):
            for j,y in enumerate(b):
                z[i+j] += x*y
        a = tuple(z)
    return a


def sub(a,b):
    return add(a,mul((-1,),b))


def signed(b):
    # Reconstruct the matrix entry polynomials from values at 100 and 101.
    # A direct permutation expansion keeps all signs.
    a,c = example(100)["rows"],example(101)["rows"]
    value = (0,)
    for p in permutations(range(4)):
        sign = (-1)**sum(p[i]>p[j] for i,j in combinations(range(4),2))
        value = add(value,mul((sign,),*((a[k][j],c[k][j]-a[k][j])
                          for k,j in zip(sorted(b),p,strict=True))))
    return value


def absolute(z):
    require(z[0]!=0,"zero at left endpoint")
    out = z if z[0]>0 else mul((-1,),z)
    require(min(out)>=0,"a determinant changes sign or needs a different argument")
    return out


def ident(a,b):
    require(not any(sub(a,b)),"polynomial identity")


def check():
    t = (100,1)
    t2 = mul(t,t)
    k2 = mul((3,),t2)
    numerator = add(sub(mul((58,),t2),mul((36,),t)),(2,))
    denom = sub(t,(3,))
    labels = frozenset(range(7))
    d = {frozenset(b):absolute(signed(b)) for b in combinations(range(7),4)}
    gains = [mul((c,),t2) if k not in (3,5) else (c,)
             for k,c in enumerate([300,1200,300,300,900,100,3])]
    tests = swaps = 0
    for b,x in d.items():
        for i in b:
            for j in labels-b:
                u = d[(b-{i})|{j}]
                slack = sub(mul(k2,x,x,gains[i]),mul(u,u,gains[j]))
                require(min(slack)>=0,("gain comparison",b,i,j,slack))
                tests += 1
                for f in b-{i}:
                    c = (labels-b)|{f}
                    v = d[(c-{j})|{i}]
                    margin = sub(mul(numerator,x,d[c]),mul(denom,u,v))
                    require(min(margin)>=0,("opposite comparison",b,f,i,j,margin))
                    swaps += 1

    # The pair for optimal gains shares two rows. Sensor numbers here
    # are one-based as in the article.
    def vol(*ids):
        return d[frozenset(i-1 for i in ids)]
    ident(mul(vol(1,2,4,5),vol(1,2,3,6)),mul(k2,vol(1,2,3,4),vol(1,2,5,6)))
    # A different pair covers the seven rows and attains V.
    ident(mul(denom,vol(1,3,5,6),vol(2,4,6,7)),
          mul(numerator,vol(1,2,5,6),vol(3,4,6,7)))
    require((len(d),tests,swaps)==(35,420,1260),"coverage")
    print("Verified 35 determinants, 420 gain inequalities and 1,260 opposite inequalities.")
    print("For every real t >= 100, kappa*^2 = 3t^2 and V = (58t^2-36t+2)/(t-3).")


if __name__=="__main__":
    arg = argparse.ArgumentParser(description=__doc__)
    arg.add_argument("--array",type=int,help="print the input for an integer t")
    opt = arg.parse_args()
    if opt.array is None:
        check()
    else:
        require(opt.array>=100,"t >= 100")
        print(json.dumps(example(opt.array)))
