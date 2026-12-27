"""Discriminating exact tests of the restricted-infimum calculations."""
from contextlib import redirect_stdout
from fractions import Fraction as Q
from io import StringIO
from itertools import product
from pathlib import Path
import runpy


def reject(label, fn, kind=None):
    try:
        with redirect_stdout(StringIO()):
            fn()
    except ArithmeticError as exc:
        if kind is not None and str(exc) != kind:
            raise
    else:
        raise ValueError("expected rejection for "+label)
    print("Rejected", label)


def vector(n, L, indices):
    """Direct scalar ratio and rewards from the attaining uniform list."""
    A = sum((1-Q(1,L))**j for j in range(1,n))
    d, w, sub = Q(1), Q(1), Q(0)
    entries = [Q(0)]*L
    for j in indices:
        for i in range(L-j):
            entries[i] += w
        y = Q(j,L)
        sub += w*y**n
        w *= y
        d += w
    entries[0] += w*L
    if list(indices) == sorted(indices):
        online = Q(0)
        for _ in range(n):
            online = sum(max(x,online) for x in entries)/L
        prophet = sum(x*((L-i)**n-(L-i-1)**n) for i,x in enumerate(entries))/L**n
        if online != d or prophet != d+w*A-sub:
            raise ValueError("attaining law")
    return (w*A-sub)/d


def run(root):
    example = runpy.run_path(str(root/"example.py"))["certificate"]
    correct = [12]+[3]*3+[2]*3+[0]*2
    r,p,q = Q(1809,1934),Q(1229,1934),Q(1192,3687)
    with redirect_stdout(StringIO()):
        example(correct,r,p,q)
    reject("one altered list entry", lambda: example([13]+correct[1:],r,p,q), "upper")
    reject("wrong ratio", lambda: example(correct,r+Q(1,10**6),p,q), "upper")
    reject("wrong first cutoff", lambda: example(correct,r,p-Q(1,10**6),q), "lower")
    reject("wrong second cutoff", lambda: example(correct,r,p,q+Q(1,10**6)), "lower")

    def half(v, t, u):
        x = Q(1,2)
        return min(t,x)+t*(min(u,x)+(1-u)*x)+2*(1-t)*x-v*(3*x-x**3)

    off = half(r,p,q)
    on = half(Q(1700,1817),Q(1144,1817),Q(46,143))
    if off != -Q(53,46416) or on != 0:
        raise ValueError("coverage outside the grid")
    print("Coverage slack at 1/2 for lengths 9 and 10", off, on)
    small = runpy.run_path(str(root/"small.py"))["check"]
    large = runpy.run_path(str(root/"range.py"))["check"]
    # Inserting a new entry and rounding old breaks have different scopes.
    n,L = 20,3
    a = max(vector(n,L,[1]*m+[2]*(n-1-m)) for m in range(n))
    A = sum(Q(L-1,L)**j for j in range(1,n))
    B = sum(Q(L,L+1)**j for j in range(1,n))
    y = Q(2,3)
    E = y*Q(3,4)**n+(1-y)*Q(2,4)**n-y**n
    if not (a < Q(1,10000) < Q(3,1000) < E/(B/A-1)-y**n):
        raise ValueError("rounding obstruction")
    reject("rounding criterion at (20,3)", lambda: small(20,3))
    if not (1+Q(1,L))**(n+1)-(1-Q(1,L))**(1-n) < Q(2,L):
        raise ValueError("insertion at (20,3)")
    n,L = 2,97
    if not (1+Q(1,L))**(n+1)-(1-Q(1,L))**(1-n) > Q(2,L):
        raise ValueError("insertion threshold")
    small(n,L)
    print("Opposite tests at (20,3) and (2,97) passed")
    full = [vector(6,5,y) for y in product(range(1,5),repeat=5)]
    small(6,5)
    print(len(full),"vectors at (6,5), reciprocal excess",max(full))
    params = Q(9,960),Q(1,96),3,Q(19,100),2,Q(26,100)
    margin=large(Q(2802,2000),Q(2804,2000),*params)
    if margin != 693:
        raise ValueError("critical margin")
    reject("overextended test rectangle",lambda: large(Q(2802,2000),Q(3000,2000),*params))
    print("Minimum rectangle margin in millionths",margin)


if __name__=="__main__":
    run(Path(__file__).resolve().parent.parent/"anc")
