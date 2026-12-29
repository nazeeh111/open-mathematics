"""Replay the A-series results on noel-friedrich/paper-packing,
revision 409da61bcb9ca1e5a601e90e242a7bf637c44995. Pass its source
directory as a positional argument. No external libraries or network.
"""
from argparse import ArgumentParser
from array import array
from ast import literal_eval
from hashlib import sha1, sha256
from itertools import combinations
from pathlib import Path
import sys

SIZES = [(1189,841), (841,594), (594,420), (420,297), (297,210),
         (210,148), (148,105), (105,74), (74,52), (52,37), (37,26)]
# Indices below are (sheet hosting the packing, sheet packed).
SCALES = {(0,8):(5,37), (0,9):(5,37), (0,10):(19,26),
          (1,9):(5,37), (1,10):(10,37), (2,9):(5,37), (2,10):(10,37)}
BLOBS = {(0,10):"f137e20a1a9c0f44147f3acf5c4a9b13d8e893e6",
         (1,10):"6fae00677a365086ffb88ac5e0e6a61ca7a28517",
         (0,9):"2fed53acaacee40f250dacadfa64ed8a234b8a6d",
         (1,9):"768d6d515c4b5edfda72560cf503b1a7c8bc8ae3"}
LAYOUTS = "7fb1fb038de86bcd97b598494af9373f19c8a70e632fb0f3faeb4c62d6e05f16"


def geometry(raw, i, j):
    w, h = SIZES[i]
    a, b = SIZES[j]
    header, frame, *tiles = [[int(t) for t in s.split()]
                             for s in raw.decode().splitlines()]
    # The stored headers differ on counting the frame and some use
    # a shortened board. Always check the actual coordinates and size.
    assert header[0] in (len(tiles), len(tiles)+1)
    assert frame[0:2] == [0, 0] and frame[2] <= w and frame[3] <= h
    if (i,j) in BLOBS:
        tiles = [(x, y, X, Y) for y, x, Y, X in tiles]
    for x, y, X, Y in tiles:
        assert 0 <= x < X <= w and 0 <= y < Y <= h
        assert (X-x, Y-y) in {(a,b), (b,a)}
    for (x,y,X,Y), (p,q,P,Q) in combinations(tiles, 2):
        assert x >= P or p >= X or y >= Q or q >= Y
    return len(tiles)


def upper(i,j):
    p,q = SCALES.get((i,j), (1,1))
    w,h,a,b = [p*d//q for d in (*SIZES[i], *SIZES[j])]
    # floor(x+t) >= floor(x)+floor(t) preserves each separation.
    assert min(w,h,a,b) > 0
    return w*h//(a*b)


def minimum_instance():
    # Compare complete sets of feasible one-dimensional partitions.
    def pairs(d, a, b):
        return {(i,j) for i in range(d//a+1)
                for j in range((d-i*a)//b+1)}
    original = (1189,841,37,26)
    reduced = (868,614,27,19)
    assert tuple(19*z//26 for z in original) == reduced
    assert tuple(37*z//27 for z in reduced) == original
    for d,e in zip(original[:2],reduced[:2]):
        a,b = pairs(d,37,26), pairs(e,27,19)
        assert a == b
        print("Matched feasible partitions", d, e, len(a))
    wide = pairs(1189,37,26)
    assert {(4,40), (23,13)} <= wide
    assert not {(16,23), (2,43)} & wide
    assert (15,11) in pairs(841,37,26)
    assert 23*27+13*19 == 868 and 15*27+11*19 == 614
    assert (12*27-17*19, 10*19-7*27) == (1,1)
    # In the A10-on-A1 comparison a one-way implication suffices.
    assert 37+31*26 > 841 and 10+31*7 == 227


def weightmap(raw, i, j, n):
    assert sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest() == BLOBS[i,j]
    w, h = SIZES[i]
    a, b = SIZES[j]
    assert raw[:8] == b'\x93NUMPY\x01\x00'
    start = 10 + int.from_bytes(raw[8:10], "little")
    spec = literal_eval(raw[10:start].decode())
    assert spec["descr"] == "<i8" and spec["shape"] == (w,h)
    arr = array("q", raw[start:])
    assert arr.itemsize == 8 and len(arr) == w*h
    if sys.byteorder == "big":
        arr.byteswap()
    assert min(arr) >= 0
    at = (lambda i,j: arr[i + w*j]) if spec["fortran_order"] else (lambda i,j: arr[i*h+j])
    prefix = [[0]*(h+1)]
    for x in range(w):
        row, tot, prev = [0], 0, prefix[-1]
        for y in range(h):
            tot += at(x,y)
            row.append(tot + prev[y+1])
        prefix.append(row)
    total = prefix[-1][-1]
    print("A",j,"in A",i,"count",n,"weight",total)
    assert total < (n+1)*10**6
    for u,v in ((a,b),(b,a)):
        least = min(prefix[x+u][y+v] - prefix[x+u][y] - prefix[x][y+v] + prefix[x][y]
                    for x in range(w-u+1) for y in range(h-v+1))
        print((u,v),"placements",(w-u+1)*(h-v+1),"minimum",least)
        assert least >= 10**6


def run(read, weights=True):
    minimum_instance()
    layouts = {}
    copies, pairs = 0, 0
    for i in range(11):
        counts = []
        for j in range(i,11):
            root = f"Am_in_An/A{j}_in_A{i}/"
            key = root + f"arrangement_A{j}_A{i}.txt"
            layouts[key] = read(key)
            n = geometry(layouts[key], i, j)
            assert n == upper(i,j), (i,j,n)
            copies += n
            pairs += n*(n-1)//2
            if weights and (i,j) in BLOBS:
                w,h = SIZES[i]
                a,b = SIZES[j]
                weightmap(read(root+f"rounded_{w}_{h}_{a}_{b}_weights.npy"), i,j,n)
            counts.append(n)
        print("A"+str(i), counts)
    assert sha256(b''.join(layouts[k] for k in sorted(layouts))).hexdigest() == LAYOUTS
    print(len(layouts), "instances", copies, "placements", pairs, "pair comparisons")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions by omitting -O.")
    p = ArgumentParser(description=__doc__)
    p.add_argument("checkout",type=Path)
    p.add_argument("--skip-weights", action="store_true",
                   help="verify all lower layouts and scaled area bounds only")
    args = p.parse_args()
    run(lambda k: (args.checkout/k).read_bytes(), not args.skip_weights)
