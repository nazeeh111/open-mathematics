"""Check the Lean coordinates against occupied cells and the packet reader.

Run from the parent of lean/ with two file arguments, the output of Lean
on DiagonalPacket.lean and on DiagonalReplay.lean respectively.
"""

from collections import Counter, defaultdict
from pathlib import Path
import hashlib
import re
import sys

if not __debug__:
    raise RuntimeError("run with assertions enabled")

from diagonal_packets import Board, Packet, Panel, read

cases = [(9, 7, 3, 4, 5), (7, 9, 4, 3, 5), (3, 2, 1, 2, 1), (3, 2, 1, 2, 9),
         (2, 3, 3, 2, 4), (5, 3, 1, 3, 6), (3, 5, 3, 1, 6),
         (2, 13, 1, 3, 8), (13, 2, 3, 1, 8)]
large = []
for k in (80, 512, 2048):
    z = (1 << k) + 7
    a,b,m = 4*z+1,3*z+1,2*z+1
    large.extend([(a,b,3,4,m),(b,a,4,3,m)])

def paint(canvas, W, H, rec, ink, stats):
    x,y,w,h=rec
    assert 0<=x<=x+w<=W and 0<=y<=y+h<=H
    for row in range(y,y+h):
        start = row*W+x
        assert not any(canvas[start:start+w]), ("overlap", rec)
        canvas[start:start+w] = bytes([ink])*w
    stats["occupied cells" if ink==1 else "vacant cells"] += w*h

def check(key, rows, stats):
    a,b,l,h,m=key
    C,D=a*l,b*h
    s=D-C
    W,H=(m-1)*C+D,(m-1)*D+C
    n=m*m*l*h
    small=key in cases
    tile_ids=range(n) if small else (0,1,11,12,13,m*12-1,m*12,m*12+1,n//2,n-2,n-1)
    gap_ids=range(m-1) if small else (0,m//2,m-2)
    assert set(rows["T"])==set(tile_ids) and set(rows["G"])==set(gap_ids)
    if small:
        bitmap=bytearray(W*H)
    panel = Panel(0,0,W,H,b,a,m,s) if abs(s)==1 else None
    binding = key in cases[:2] or not small
    if binding:
        board = Board(W,H,a,b)
        word = board.encode([Packet(0,0,s,s,m)])
        raw = read(W,H,a,b,n,word)
        scaled = read(W*3+1,H*3+2,a*3,b*3,n,word)
    for i,rec in rows["T"].items():
        x,y,w,t=rec
        assert 0<=x<x+w<=W and 0<=y<y+t<=H
        assert (w,t) in ((a,b),(b,a))
        if small:
            paint(bitmap,W,H,rec,1,stats)
            stats["full tile reads"] += 1
        else:
            stats["large tile reads"] += 1
        if panel is not None:
            assert panel.tile(i)==rec
            stats["panel comparisons"] += 1
        if binding:
            assert raw.tile(i)==rec
            assert scaled.tile(i)==tuple(v*3 for v in rec)
            stats["binary reader comparisons"] += 2
    for i,rec in rows["G"].items():
        x,y,w,t=rec
        q=i+1
        assert (x,y)==(q*C+min(0,s), q*D-max(0,s))
        assert w==t==abs(s)
        if small:
            paint(bitmap,W,H,rec,2,stats)
        stats["hole reads"] += 1
    if small:
        assert 0 not in bitmap
        assert bitmap.count(1)==n*a*b
        assert bitmap.count(2)==(m-1)*s*s
        stats["full inputs"]+=1
    else:
        stats["large inputs"]+=1
        stats["max count bits"]=max(stats["max count bits"],n.bit_length())

def main():
    if len(sys.argv)!=3:
        raise SystemExit("expected the axiom log followed by the position log")
    src=Path(__file__).with_name("lean").joinpath("DiagonalPacket.lean").read_text()
    declared=re.findall(r"^#print axioms (\S+)$",src,re.MULTILINE)
    assert len(declared)==24
    assert not re.search(r"\b(?:sorry|admit|axiom|unsafe|native_decide|implemented_by)\b",src)
    reports=Path(sys.argv[1]).read_text().splitlines()
    rows=defaultdict(lambda: {"T":{}, "G":{}})
    digest=hashlib.sha256()
    for line in Path(sys.argv[2]).read_text().splitlines():
        kind, *data = line.split()
        assert kind in ("T","G") and len(data)==10, line[:100]
        nums=tuple(map(int,data))
        key,index=nums[:5],nums[5]
        assert index not in rows[key][kind]
        rows[key][kind][index]=nums[6:]
        digest.update((line+"\n").encode())
    for name,line in zip(declared,reports,strict=True):
        prefix=f"'PalletLoading.DiagonalPacket.{name}' depends on axioms: "
        assert line.startswith(prefix)
        assert set(line[len(prefix):].strip("[]").split(", "))<={"propext","Classical.choice","Quot.sound"}
    assert set(rows)==set(cases+large)
    stats=Counter()
    for key,data in rows.items():
        check(key,data,stats)
    print(len(reports),"axiom reports checked")
    for k,v in sorted(stats.items()):
        print(k,v)
    print("Lean position stream SHA-256",digest.hexdigest())

if __name__=="__main__":
    main()
