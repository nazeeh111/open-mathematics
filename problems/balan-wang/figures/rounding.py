"""Check a 22-bit collision in the unit ball. Uses only integers and fractions."""
import argparse
import json
from fractions import Fraction
from math import isqrt
from pathlib import Path

HERE = Path(__file__).resolve().parent
L = (1 << 22) - 1
CENTER = 1_826_000


def need(ok,what):
    if not ok:
        raise ValueError(what)


def dot(x,y):
    return sum(a*b for a,b in zip(x,y,strict=True))


def norm2(x):
    return dot(x,x)


def combine(a,x,b,y):
    return [a*r+b*s for r,s in zip(x,y,strict=True)]


def code(square,bits):
    """Nearest integer to (2**bits - 1) sqrt(square). Ties round up."""
    need(0<=square<=1 and type(bits) is int and bits>=1,"rounding domain")
    scaled = 4*((1<<bits)-1)**2*square
    return (isqrt(scaled.numerator//scaled.denominator)+1)//2


def lower(square,digits=12):
    """Truncate a positive square root. Used only for display."""
    step = 10**digits
    v = isqrt((square.numerator*step*step)//square.denominator)
    return f"{v//step}.{v%step:0{digits}d}"


def check(matrix,w):
    need(type(matrix) is list and len(matrix)==47 and all(
        type(row) is list and len(row)==24 and all(type(t) is int for t in row)
        for row in matrix),"integer matrix dimensions")
    for i,row in enumerate(matrix):
        need(row==[(pow(i,j,53)+26)%53-26 for j in range(24)],"power array")
    need(type(w) is dict and set(w)=={"format","x","y"} and w["format"]=="critical-signals-v1","signal file")
    x0,y0 = w["x"],w["y"]
    need(type(x0) is list and type(y0) is list and len(x0)==len(y0)==24
         and all(type(u) is int for u in x0+y0),"signals")
    v,h = combine(1,x0,1,y0),combine(1,x0,-1,y0)
    r = matrix[16]
    a,b = abs(dot(r,v)),abs(dot(r,h))
    need(a*b>0,"two distinct amplitudes")
    # The physical signals are sqrt(scale) times x and y. Keep the
    # single square root symbolic, even when rounding the readings.
    x,y = [combine(2048*CENTER*b,v,s*1023*a,h) for s in [1,-1]]
    scale = Fraction(norm2(r),(2048*L*a*b)**2)
    lengths = [scale*norm2(z) for z in (x,y)]
    need(max(lengths)<1 and min(lengths)>Fraction(94,100)**2,"unit ball")
    distance = scale*min(norm2(combine(1,x,s,y)) for s in [1,-1])
    need(Fraction(13617,10000)**2 < distance < Fraction(13618,10000)**2,"distance up to sign")
    readings = [[scale*dot(z,row)**2/norm2(row) for z in (x,y)] for row in matrix]
    need([i for i,(u,v) in enumerate(readings) if u!=v]==[16],"one differing sensor")
    need(sorted(readings[16])==[Fraction((2048*CENTER+s*1023)**2,(2048*L)**2)
                               for s in (-1,1)],"amplitudes at sensor 17")
    out = {}
    for bits in range(1,31):
        values = [[code(s,bits) for s in row] for row in readings]
        changed = [i for i,(u,v) in enumerate(values) if u!=v]
        need(changed==([] if bits<=22 else [16]),"all readings at "+str(bits)+" bits")
        out[bits] = values
    need(out[22][16]==[CENTER,CENTER],"22-bit level")
    return dict(scale2=[scale.numerator,scale.denominator],vectors=[x,y],
                lengths=[lower(t) for t in lengths],distance=lower(distance),
                amplitudes=[[lower(s) for s in row] for row in readings],codes=out)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--json",action="store_true",help="export exact signals, truncated lengths and readings, and all codes")
    args = parser.parse_args()
    data = json.loads((HERE.parent/"dispersion/large/mod-24.json").read_text())
    w = json.loads((HERE.parent/"pairs/witness/mod-24-1-omega.json").read_text())
    result = check(data["rows"],w)
    if args.json:
        print(json.dumps(result))
        return
    print("Signal lengths (truncated)",*result["lengths"])
    print("Signal distance up to sign (truncated)",result["distance"])
    print("Only sensor 17 differs before rounding. Amplitudes (truncated)",*result["amplitudes"][16])
    for k in (21,22,23,24):
        print(k,"bits. Sensor 17 codes",*result["codes"][k][16])
    print("All 47 codes agree at every depth 1 to 22. One differs at each depth 23 to 30.")
    print("Any deterministic decoder has error above 0.68085 on at least one signal at 22 bits.")


if __name__=="__main__":
    main()
