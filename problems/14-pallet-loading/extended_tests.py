"""Supplementary decisions in the original five-integer model.

Only take exclusions at the count for which they were proved. Return None
on an inconclusive test. Short proof fields can be replayed with these
modules. All public tile addresses are zero-based.
"""
from math import gcd

from corner_bounds import conditions
from dense_certificate import certify, refutes, verify
from mesh_bound import inspect
from signed_strip import Pallet
from threshold import classify
from two_mixed import solve


def extended(A,B,a,b,n):
    args = A,B,a,b,n
    decision = classify(*args)
    if decision is not None:
        return decision, "uniform walls or rounded Barnes bound", None

    g = gcd(a,b)
    W,H,u,v = A//g,B//g,a//g,b//g
    N,t = divmod(W*H,u*v)
    # Include n below N for the constructive lower bounds.
    if 0<t<min(u,v)-1:
        if abs(u-v)==2:
            try:
                plan = Pallet(A,B,a,b)
            except ValueError:
                pass
            else:
                ok = plan.fits(n)
                if ok is not None:
                    return ok, "equal residue signs", (*plan.normalized,plan.swap,plan.certified)
        code = certify(*args)
        if code is not None:
            if not verify(*args,code):
                raise ArithmeticError("dense checkerboard rejected")
            return True, "dense checkerboard", code
        if refutes(*args):
            return False, "reciprocal step bound", None

    if n==N and t>0:
        for x,y in ((u,v),(v,u)):
            # A single branch at a tie is insufficient for a general NO.
            if t%2==0 and t//2+2<min(x,y):
                try:
                    ok,layout = solve(W,H,x,y)
                except ValueError:
                    pass
                else:
                    if ok is not None:
                        if ok and layout.count!=n:
                            raise ArithmeticError("wrong two-class count")
                        return ok, "two vacancy classes", (x,y,t//2)

            if t>=min(x,y)-1:
                continue
            info = inspect(W,H,x,y)
            if info.get("excluded"):
                return False, "lattice obstruction", (x,y,info["status"])
            if "p" not in info:
                continue
            p,q,e,f = (info[k] for k in ("p","q","e","f"))
            record = conditions(x,y,t,p,q,e,f)
            if (record["W"],record["H"],record["N"])!=(W,H,N):
                raise ArithmeticError("wrong corner test board")
            failed = tuple(k for k,ok in record["flags"].items() if not ok)
            if failed:
                return False, "corner and boundary tests", (x,y,t,p,q,e,f,failed)
    return None
