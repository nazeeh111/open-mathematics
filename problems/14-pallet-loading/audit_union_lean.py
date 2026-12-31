"""Replay evaluated Lean outputs against the paper's physical and binary readers.

See replay-sweeps.md to generate the temporary Lean file, elaborate it
and compare the returned records. This test harness is independent of
the proofs in PacketUnion.lean.
"""
from collections import Counter
from pathlib import Path
from itertools import product
from hashlib import sha256
import re
import sys

if not __debug__:
    raise RuntimeError("assertions required")

here = Path(__file__).resolve().parent
from diagonal_packets import Board, Packet, Panel, read
from audit_diagonal_packets import cycle

def combine(panels):
    """Unite adjacent equal-orientation grid envelopes with a full common side."""
    while True:
        for i,p in enumerate(panels):
            for j,q in enumerate(panels):
                if i==j or p.m>1 or q.m>1 or p.h!=q.h or p.w!=q.w:
                    continue
                if p.x+p.dx==q.x and p.y==q.y and p.dy==q.dy:
                    merged=Panel(p.x,p.y,p.dx+q.dx,p.dy,p.w,p.h)
                elif p.y+p.dy==q.y and p.x==q.x and p.dx==q.dx:
                    merged=Panel(p.x,p.y,p.dx,p.dy+q.dy,p.w,p.h)
                else:
                    continue
                break
            else:
                continue
            break
        else:
            return panels
        panels=[p for k,p in enumerate(panels) if k not in (i,j)]+[merged]

def physical(a,b,W,H,n,flags,g,boxes):
    A,B=(H,W) if flags & 2 else (W,H)
    u,v=(b,a) if flags & 1 else (a,b)
    args=(g*A+g-1,g*B+g//2,g*u,g*v,n)
    board=Board(*args[:4],flags)
    word=board.encode(boxes)
    packing=read(*args,word)
    return (args,flags,packing.panels,packing.tile,range(n))

def all_inputs():
    for flags in range(4):
        for s in (1,-1):
            a,b,W,H=(9,7,136,139) if s==1 else (7,9,139,136)
            yield physical(a,b,W,H,300,flags,1 if flags==0 else 3,[Packet(0,0,s,s,5)])
    for weights in ([1]*9,[1,2,0,1,1,1,2,0,1],[1,0,2,1,1,1,0,2,1]):
        yield physical(17,13,681,688,2120,0,1,cycle(weights))
    yield physical(17,13,681,688,2119,3,2,cycle([1,2,0,1,1,1,2,0,1]))
    for bits,s in product((80,512,2048),(1,-1)):
        k=2**bits+7
        a,b=4*k+1,3*k+1
        l,h=3,4
        if s<0:
            a,b,l,h=b,a,h,l
        m=2*k+1
        W,H=m*a*l+s,m*b*h-s
        n=12*m*m
        args,flags,panels,tile,_=physical(a,b,W,H,n,0,1,[Packet(0,0,s,s,m)])
        yield args,flags,panels,tile,[0,1,11,12,12*m-1,12*m,n//2,n-2,n-1]

def as_record(flags,panels):
    def rec(p):
        return "⟨"+", ".join(str(x) for x in vars(p).values())+"⟩"
    return "⟨%s, %s, [%s]⟩" % (str(bool(flags&2)).lower(),str(bool(flags&1)).lower(),
                                    ",\n".join(map(rec,panels)))

def mixed_reference(source):
    p=Board(681,688,17,13)
    pack=combine(p.panels(cycle([1,2,0,1,1,1,2,0,1])))
    assert len(pack)==29 and sum(p.count for p in pack)==2120
    raw=source.split("def mixed : Record := ",1)[1].split("\n\n",1)[0]
    assert "".join(raw.split())=="".join(as_record(0,pack).split())
    return pack

def make(source):
    out=[source,"""
namespace PalletLoading.PacketUnion

private def report (case A B u v n : ℕ) (data : Record) (idx : List ℕ) : IO Unit := do
  let ok := verify A B u v n data
  IO.println s!"V {case} {ok} {data.panels.length} {total data.panels}"
  if ok then
    let g := u.gcd v
    for i in idx do
      let z := originalTile g data i
      IO.println s!"T {case} {i} {z.x} {z.y} {z.w} {z.h}"
""".replace("case","cid")]
    for case,(args,flags,panels,_,queries) in enumerate(all_inputs()):
        seq="(List.range %d)"%len(queries) if isinstance(queries,range) else str(queries)
        out.append("#eval report %d %s %s %s" % (case," ".join(map(str,args)),
                                                     as_record(flags,panels),seq))
    out.append("#eval report 18 681 688 17 13 2120 mixed (List.range 2120)")
    out.append("""
example : verifyAt 136 139 9 7 300 2 five = false := by rfl
example : verifyAt 136 139 9 7 300 0 five = false := by rfl
example : verifyAt 136 139 9 7 0 1 five = false := by rfl
example : verifyAt 136 139 9 7 300 1 five = true := by rfl
example : verify 135 139 9 7 300 five = false := by rfl
example : verify 136 138 9 7 300 five = false := by rfl
example : verify 136 139 8 7 300 five = false := by rfl
example : verify 2 2 2 1 1 ⟨false,false,[⟨0,0,1,2,1,2,1,0⟩,⟨0,0,1,2,1,2,1,0⟩]⟩
  = false := by rfl
example : verify 2 2 2 1 2 ⟨false,false,[⟨0,0,1,2,1,2,1,0⟩,⟨1,0,1,2,1,2,1,0⟩]⟩
  = true := by rfl
example : verify 8 8 3 2 1 ⟨false,false,[⟨0,0,4,6,3,2,1,0⟩]⟩ = false := by rfl
example : verify 136 139 9 7 1 ⟨false,false,[⟨0,0,136,139,7,9,5,0⟩]⟩ = false := by rfl
example : verify 136 139 9 7 1 ⟨false,false,[⟨0,0,135,139,7,9,5,1⟩]⟩ = false := by rfl
example : verify 136 139 9 7 1 ⟨false,false,[⟨0,0,136,139,7,9,4,1⟩]⟩ = false := by rfl
example : read 136 139 9 7 300 five 300 = none := by rfl
example : read 135 139 9 7 300 five 0 = none := by rfl

end PalletLoading.PacketUnion""")
    return "\n".join(out)+"\n"

def paint(A,B,data):
    ink=bytearray(A*B)
    for x,y,w,h in data:
        assert 0<=x<x+w<=A and 0<=y<y+h<=B
        for b in range(y,y+h):
            start=b*A+x
            assert not any(ink[start:start+w])
            ink[start:start+w]=bytes([1])*w
    return ink

def check(src,ev):
    names=re.findall(r"^#print axioms (.+)$",src,re.M)
    assert not re.search(r"\b(?:sorry|admit|axiom|unsafe|native_decide|implemented_by)\b",src)
    assert len(names)==28
    lines=ev.splitlines()
    clean=lines[:len(names)]
    assert len(clean)==len(names)
    for name,line in zip(names,clean,strict=True):
        prefix="'PalletLoading.PacketUnion.%s' depends on axioms: "%name
        assert line.startswith(prefix),line
        assert set(line[len(prefix):].strip("[]").split(", "))<={"propext","Quot.sound","Classical.choice"}
    stats=Counter()
    entries={}
    expected=list(all_inputs())
    merged=mixed_reference(src)
    expected.append(((681,688,17,13,2120),0,merged,None,range(2120)))
    for line in lines[len(names):]:
        kind,case,*data=line.split()
        case=int(case)
        if kind=="V":
            assert case not in entries
            accepted,size,n=data
            assert accepted=="true"
            assert int(size)==len(expected[case][2])
            assert int(n)==sum(p.count for p in expected[case][2])
            entries[case]={}
        else:
            assert kind=="T"
            i,x,y,u,v=map(int,data)
            assert case in entries and i not in entries[case]
            entries[case][i]=x,y,u,v
    assert sorted(entries)==list(range(len(expected)))
    for case,(args,flags,panels,tile,seq) in enumerate(expected):
        A,B,u,v,n=args
        table=entries[case]
        assert sorted(table)==list(seq)
        for i,xy in table.items():
            if tile:
                assert xy==tile(i)
                stats["binary comparisons"]+=1
            x,y,w,h=xy
            assert 0<=x<x+w<=A and 0<=y<y+h<=B and (w,h) in ((u,v),(v,u))
        if isinstance(seq,range):
            ink=paint(A,B,table.values())
            assert ink.count(1)==n*u*v
            stats["painted cells"]+=ink.count(1)
            stats["small tiles"]+=n
            stats["complete inputs"]+=1
            if case==9:
                original=ink
            if case==18:
                assert original==ink and sorted(table.values())==sorted(entries[9].values())
        else:
            stats["large inputs"]+=1
            stats["large addresses"]+=len(table)
            stats["max count bits"]=max(stats["max count bits"],n.bit_length())
    print(len(names),"axiom reports checked")
    for k,v in sorted(stats.items()):
        print(k,v)
    print("Mixed source verified by merging 81 panels into 29, preserving all 2120 rectangles")
    print("Lean outputs SHA256",sha256(ev.encode()).hexdigest())

if __name__=="__main__":
    src=(here/"lean"/"PacketUnion.lean").read_text()
    mixed_reference(src)
    if sys.argv[1]=="prepare":
        with Path(sys.argv[2]).open("x") as f:
            f.write(make(src))
    elif sys.argv[1]=="check":
        check(src,Path(sys.argv[2]).read_text())
    else:
        raise SystemExit("pass prepare <new_lean_path> or check <log_path>")
