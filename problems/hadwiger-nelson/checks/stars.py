"""Reproduce the moving-angle certificate. Python >=3.10, C++17 and __int128.

Compile checks/moving.cpp and supply the executable as the only argument.
Only wall.json is numeric input. No floating point, downloaded library,
precomputed histogram or stored output enters the proof.
"""
from fractions import Fraction as Q
from itertools import accumulate
from pathlib import Path
from subprocess import run
import argparse
import json
import wave as wall  # Local checks/wave.py, not the audio module
from compass import check, S

TICKS = 10**12
PRECISION = 10**15
F = 100000
CLUSTER = 36500
LIMIT = 180
W = Q(92367769168885,10**14)
CORNER = Q(4,40000*20000)/W
SEAM = Q(2,80000*40000*10**6)/W/Q(3141593,10**6)


def knot_input(data):
    width = Q(data["halfwidth"])
    split = Q(data["split"])
    check(width == W and split == Q(257146337891,TICKS))
    check([len(p) for p in data["slopes"]] == [129,2049])
    values = [int(TICKS*width),int(TICKS*split)]
    panels = [(Q(1,4),split),(split,Q(3,8))]
    for i,profile in enumerate(data["slopes"]):
        lo,hi = panels[i]
        n = len(profile)-1
        values.append(n)
        for j,value in enumerate(profile):
            r = wall.costs(lo+(hi-lo)*j/n,Q(value,data["scale"]),i==0)[1]
            low = r[0]*TICKS//S
            check(-(-r[1]*TICKS//S)-low <= 2)
            values.append(low)
    return "\n".join(map(str,values))+"\n"


def suffix(a):
    return list(reversed(list(accumulate(reversed(a)))))


def corner_oracle(histogram):
    freq = [0]*10002
    for u,n in histogram:
        check(type(u) is int and 0<=u<10000)
        check(type(n) is int and 0<n<=48000 and freq[u]==0)
        freq[u] = n
    check(sum(freq)==48000)
    count = suffix(freq)
    mass = suffix([u*n for u,n in enumerate(freq)])

    def score(d,k):
        # max(0,4ku-Kd,d^2u-Fd) summed over boxes. The three
        # expressions appear in this order as u increases.
        a = min(10001,max((F+d-1)//d,
                ((F-CLUSTER)*d-1)//(d*d-4*k)+1 if d*d>4*k else 10001))
        b = min(a,(CLUSTER*d-1)//(4*k)+1 if k else 10001)
        raw = (d*mass[a]-F*count[a])*d
        raw += 4*k*(mass[b]-mass[a])-CLUSTER*d*(count[b]-count[a])
        return raw*PRECISION*CORNER.numerator//(d*d*F*CORNER.denominator)
    return score


def finish(table):
    corner = corner_oracle(table["corner"])
    curves = table["seam"]
    check(len(curves)==11)
    lines = [(n,p) for _,_,n,p,_ in curves]
    large = corner(LIMIT,0)
    low = (large,LIMIT,0,large,0)
    examined = 0
    for d in range(1,LIMIT):
        for k in range(d*d//4+1):
            examined += 1
            near = corner(d,k)
            raw = max(0,max(n*d-p*k for n,p in lines))
            far = raw*PRECISION*SEAM.numerator//(d*SEAM.denominator)
            low = min(low,(near+far,d,k,near,far))
    credit,d,k,near,far = low
    # One half of the sum of credits at both ends of all edges.
    risk = Q(40771451705,10**16)-Q(credit,PRECISION)
    check(0<risk<1)
    edges = int(1/risk)
    check(edges*risk<1)
    return dict(scale=PRECISION, seam=curves, corner_bins=len(table["corner"]),
                cutoff=[LIMIT,large], degree_edge_checks=examined,
                worst_case=dict(degree=d,opposite_pairs=k,corner=near,seam=far),
                star_credit=credit, risk_upper=str(risk), edges=edges,
                slack=str(1-edges*risk))


def results(executable):
    data = json.loads(Path(__file__).with_name("wall.json").read_text())
    wall.certify(data)
    raw = run([str(executable.resolve())],input=knot_input(data),
              check=True,text=True,capture_output=True)
    answer = finish(json.loads(raw.stdout))
    check(answer["edges"]>=315528)
    return answer


if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("executable",type=Path)
    print(json.dumps(results(parser.parse_args().executable),indent=2))
