"""Exact performance comparisons for the four-dimensional random example.

This file checks deterministic implications of the certificates. No noise
samples or floating point operations enter these tests. The finite-noise
bounds use the elementary spherical-density estimate in the paper.
"""
from fractions import Fraction as F
from pathlib import Path
import json
from check import (array, bracket, decimal, inclusions, masses, need, root, verify)

BASE = Path(__file__).resolve().parent
NAME = "random-4.json"


def load(folder):
    return json.loads((BASE/folder/NAME).read_text())


def prove():
    record = load("records")
    src = load("../orbits/unit")
    other = load("../orbits/scale")
    a = src["rows"]
    n,m = array(a)
    need((n,m)==(7,4) and a==other["rows"],"fixed example")
    z = verify(record,src,14)
    w = other["weights"]
    alt = masses(a,w)
    slo,shi,_ = bracket(a,w,min(alt,key=alt.get),14)
    alt_cap = max(inclusions(n,alt.items()))
    alt_omega = slo/root(alt_cap,18,True)
    need(alt_omega>F("0.01866695"),"alternative")
    need(shi/root(alt_cap,18)<F("0.01866696") and
         alt_cap>F("0.982225")**2, "alternative rounded comparison")
    rows = []
    for loss in (F(0),F(1,10**6)):
        # Cover every design with volume probability at least (1-loss)
        # times optimal, including the exact optimizer.
        delta = root(1-(1-loss)*z["minimum"]/z["entropy"],18,True)
        cap_lo = root(z["cap2"],18)-delta
        cap_hi = root(z["cap2"],18,True)+delta
        need(0<cap_lo<=cap_hi<=1,"projector bound")
        low = (z["lo"]-delta)/cap_hi
        high = (z["hi"]+delta)/cap_lo
        need(low>0 and alt_omega>high,"separated scores")
        # For unit signals in dimension four, the density of one
        # coordinate is <= 1. E||N(0,I_7)||^3 <= 21.
        sig = F(1,10**12)
        c = 20*n*n*3
        saving = m*(alt_cap-cap_hi**2)-c*sig*(1/low**4+1/alt_omega**4)
        factor = alt_omega/high
        need(6*F(1,1000)<min(low,alt_omega),"minimax radius")
        if loss==0:
            need(F("0.01618352")<low<=high<F("0.01618353") and
                 cap_hi<F("0.907803"),"exact optimum rounded comparison")
            need(factor>F("1.1534") and saving>F("0.45"),"optimal claims")
        else:
            need(F("0.01506536")<low<=high<F("0.01730415") and
                 cap_hi<F("0.908804"),"tolerant rounded comparison")
            need(factor>F("1.077") and saving>F("0.4"),"one part per million")
        rows.append((loss,low,high,factor,saving))
    return rows


if __name__=="__main__":
    for loss,lo,hi,factor,saving in prove():
        print("loss fraction",loss,"cap-normalized score",
              decimal(lo,12),"to",decimal(hi,12,True),
              "minimax factor >=",decimal(factor,8),
              "MSE gain / variance >=",decimal(saving,8))
