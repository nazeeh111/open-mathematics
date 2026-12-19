#!/usr/bin/env python3
"""Reconstruct the 500- and 680-coordinate codes from public JSON data.

Uses project seed geometry and the public BPZ tables, independently of
the original verifiers. No program from a downloaded source runs.
"""
from collections import Counter
from dataclasses import dataclass
from functools import cache
from hashlib import sha256
from itertools import combinations, product
from math import prod
import argparse
import json
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError("assertions required")
ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from fetch import materialize
from verify import SEED, physical, near, ball, ten_turn, read, DATA, bits

PINS = read(Path(__file__).with_suffix(".json"))
SOURCES = {
    "tandon": ("tandonravi/C7-Shannon-Capacity-Heterogeneous-Recursion",
               "c753408492dde92a239708986d16c15dbf6c3235"),
    "tang": ("gomyway/c9-shannon-c7-lower-bound-certificate",
             "b5d6c2c2c981f89f5c62f3db9d26dab045464f81"),
}


ADDITIONAL = {"roeh/certificates/c9.json":
              "bbd4224dfca15519cbc2340a195c11295aa904719c643ced277738688abe0d67"}


def get(root, fetch, extra=False):
    if fetch:
        for name, (repo, revision) in SOURCES.items():
            materialize(root, name, repo, revision, PINS)
        if extra:
            materialize(root, "roeh", "AndreRoehrig/optimization-constants-certificates",
                        "812a0aa62e5ca32d6c3d09efa98045dca0bc6489", ADDITIONAL)
    tables = {}
    for name, expected in (PINS | (ADDITIONAL if extra else {})).items():
        blob = (root/name).read_bytes()
        assert sha256(blob).hexdigest() == expected, name
        tables[Path(name).stem] = json.loads(blob)
    return tables


# The product and terminal lists come from the project's pinned BPZ data.
RULES = read(DATA/"rules.json")
BASE = RULES["S2a"]
LABELS = tuple("BNADOHV")
EDGES = "BO BH BV NA ND NO NH NV AD AH DV".split()
SCH = dict(BASE, N=["nN", "uD", "wA"], A=["aN", "vD"], D=["dN", "zA"])
MORE = "na nd ad nO nH nV aH dV uN wN uv wz".split()


def separated(patterns, extra=False):
    """Check separation within each list and on every required label pair."""
    apart = set(EDGES + (MORE if extra else []))
    def witness(a, b):
        return any(x+y in apart or y+x in apart for x, y in zip(a,b,strict=True))
    for rows in patterns.values():
        assert all(witness(a,b) for a,b in combinations(rows,2))
    if len(patterns)>1:
        assert set(patterns) == set(LABELS)
        for x,y in EDGES:
            assert all(witness(a,b) for a,b in product(patterns[x],patterns[y]))


def multiply(rule, *choices):
    return {name: sum(prod(block[label] for block,label in zip(choices,row,strict=True))
                      for row in rows)
            for name, rows in rule.items()}


def count(rows, atoms):
    return sum(prod(len(atoms[k]) for k in row) for row in rows)


def all_size(group, atoms):
    return {s:count(rows,atoms) for s,rows in group.items()}


def swap(t):
    return {s:t[dict(A='D',D='A',H='V',V='H').get(s,s)] for s in LABELS}


def ten_data(seed):
    B,N,A,D,O,H,V=SEED
    assert len(seed["X"])==len(seed["I0"])==367
    assert set(N+A+D)==set(seed["X"]) and set(B+O)==set(seed["I0"])
    assert set(H)==set(seed["PH"]) and set(V)==set(seed["PV"])
    atoms = {c: tuple((i,) for i in u) for c,u in zip(LABELS,SEED,strict=True)}
    for x,y in EDGES:
        assert not (physical(SEED[LABELS.index(x)])[1] & physical(SEED[LABELS.index(y)])[0])
    def pair(tag, name, rows):
        key=tag+name
        a=[(x[0],y[0]) for s,t in rows for x in atoms[s] for y in atoms[t]]
        assert len(a)==len(set(a))
        atoms[key]=tuple(a)
        return key
    for s in LABELS:
        pair("2",s,BASE[s])
    # Only the labels A and D for the other orientation are needed explicitly.
    for s in "AD":
        pair("r",s,[dict(A="D",D="A",N="N")[u]+v for u,v in BASE[s]])
    assert set(atoms["rA"]+atoms["rD"])==set(atoms["2A"]+atoms["2D"])
    # The BPZ seed is arranged in five-letter groups. T is a coordinate
    # permutation and two reflections. Only the eight simultaneous edits
    # to the image of the ten-letter code require new distance tests.
    ten=atoms["2B"]+atoms["2O"]
    original={(ten_turn(a),ten_turn(b)) for a,b in ten}
    assert len(original)==len(ten)==134753
    changes=[(tuple(a),tuple(b)) for a,b in seed["exchanges"]["pairs"]]
    rm={a for a,b in changes}
    add={b for a,b in changes}
    assert len(add)==len(rm)==len(changes)==8 and rm<=original and not add & original
    def neighbours(q):
        a,b=q
        return {(x,y) for x,y in original if (ball(a)>>x)&1 and (ball(b)>>y)&1}
    for a,b in changes:
        assert neighbours(b)=={a}
    assert all(not ((ball(a)>>c)&1 and (ball(b)>>d)&1)
               for (a,b),(c,d) in combinations(add,2))
    inside=neighbourhood(atoms["2N"])
    def touches(v):
        return (inside[v[0]]>>v[1])&1
    assert all(touches(x) and not touches(y) for x,y in changes)
    bins=[[],[]]
    for q in (original-rm)|add:
        bins[touches(q)].append(q)
    atoms["q"],atoms["p"]=map(tuple,bins)
    assert len(atoms["q"])==27488
    return atoms


def neighbourhood(atom):
    """Masks of the second group after dilation in all ten letters."""
    out=[0]*7**5
    for x,y in atom:
        out[x] |= 1<<y
    out=[near(a) if a else 0 for a in out]
    for h in (1,7,49,343,2401):
        out=[m | out[i+h if i//h%7<6 else i-6*h] | out[i-h if i//h%7 else i+6*h]
             for i,m in enumerate(out)]
    return out


def fifteen(orientation):
    # The ten-letter code at the left is a single atom in each rectangle.
    table={k:[("2"+c,e) for c,e in rule] for k,rule in BASE.items()}
    if orientation=="ordinary":
        return table
    if orientation=="equal":
        table.update(N=[("2N","N"),("q","A"),("q","D")],
                     A=[("2A","N"),("p","D")],D=[("2D","N"),("p","A")])
    else:
        assert orientation=="one"
        # Only auxiliary sets are used for this orientation.
        table=dict(N=[("2N","N"),("q","D"),("2A","A"),("2D","A")],
                   A=[("rA","N"),("p","D")],D=[("rD","N"),("2N","A")])
    return table


def contacts(atoms):
    """Measure two bits per source word, for contact with N and with A+D."""
    single={k:[(k,)] for k in LABELS}
    pair={k:[("2"+k,)] for k in LABELS}
    sources={1:single,2:pair,3:fifteen("equal")}
    target={"5":single, "10":pair, "X":fifteen("ordinary"),
            "h":fifteen("equal"), "A":fifteen("one")}

    @cache
    def cover(k):
        if len(atoms[k][0])==1:
            return [near(bits(u for u, in atoms[k]))]
        return neighbourhood(atoms[k])

    @cache
    def parts(source, goals, transform):
        # Bit i tests contact with the ith target rectangle at this position.
        masks=tuple(cover(t) for t in goals)
        def record(word):
            if transform:
                word=tuple(map(ten_turn,word))
            u,v=(0,word[0]) if len(word)==1 else word
            return sum(((mask[u]>>v)&1)<<j for j,mask in enumerate(masks))
        return Counter(record(w) for w in atoms[source])

    @cache
    def histogram(ref, transform=True):
        dest=target[ref]
        boxes=dest["N"]+dest["A"]+dest["D"]
        cols=tuple(zip(*boxes,strict=True))
        n=(1<<len(dest["N"]))-1
        d={"5":1,"10":2}.get(ref,3)
        result={}
        for role,rectangles in sources[d].items():
            h=Counter()
            for box in rectangles:
                counts=Counter({(1<<len(boxes))-1:1})
                for k,goals in zip(box,cols,strict=True):
                    label=parts(k,goals,transform)
                    q=Counter()
                    for b,c in label.items():
                        for a,f in counts.items():
                            q[a&b]+=c*f
                    counts=q
                for a,f in counts.items():
                    h[int(bool(a&n))+2*int(bool(a&~n))]+=f
            assert sum(h.values())==count(rectangles,atoms)
            result[role]=h
        return result

    # Parity relative to the product of the reference blocks. Mask 0
    # means no contact, 1 means even only, 2 odd only, 3 both.
    def join(a,b):
        seen={x^y for x,y in product((0,1),repeat=2) if (a>>x)&1 and (b>>y)&1}
        return sum(1<<z for z in seen)

    @cache
    def series(refs):
        if len(refs)==1:
            return histogram(refs[0])
        first,last=series(refs[:-1]),histogram(refs[-1])
        result={}
        for label,factors in BASE.items():
            h=Counter()
            for s,t in factors:
                for i,x in first[s].items():
                    for j,y in last[t].items():
                        h[join(i,j)]+=x*y
            result[label]=h
        return result

    # Cross-check masks by a second evaluation. Products preserve the
    # total, contact count, pure contact count and signed pure count.
    def signed(refs):
        def read_one(r):
            return {s:(sum(v.values()),sum(v.values())-v[0],v[1]+v[2],v[1]-v[2])
                    for s,v in histogram(r).items()}
        f=read_one(refs[0])
        for r in refs[1:]:
            g=read_one(r)
            old=f
            f={k:tuple(sum(old[i][j]*g[m][j] for i,m in pairs)
                       for j in range(4)) for k,pairs in BASE.items()}
        size,contact,pure,sign=tuple(f["B"][i]+f["O"][i] for i in range(4))
        assert (pure-sign)%2==0
        return size,size-contact+(pure-sign)//2

    def measure(refs, aux=False):
        if aux:
            assert len(refs)==1
            h=histogram(refs[0],False)
            letters="NAD"
        else:
            h=series(tuple(refs))
            letters="BO"
        z=sum((h[k] for k in letters),Counter())
        ans=sum(z.values()),z[0]+z[2]
        if not aux:
            assert ans==signed(refs)
        print("auxiliary" if aux else "transformed",refs,*ans,flush=True)
        return ans
    return measure


@dataclass(frozen=True,eq=False)
class Gadget:
    width: int
    sizes: dict
    head: tuple
    # When supplied, an expression for the neutral part as the even
    # subcode of a sequence of small reference chunks.
    ref: tuple=()

    def turned(self):
        return Gadget(self.width,swap(self.sizes),("swap",self.head),self.ref)

    def own(self):
        n=self.sizes
        return n["N"]+n["A"]+n["D"],n["A"]+n["D"]


def combine(left,right,neutral=None,books=None):
    total=left.width+right.width
    # Identical inputs give identical main families. The auxiliary
    # replacement changes only N, A, D. Compare the operand objects.
    main=(left,right)
    out=multiply(BASE,left.sizes,right.sizes)
    if neutral is None:
        assert books is None
        return Gadget(total,out,main,left.ref+right.ref if left.ref and right.ref else ())
    assert (left.width,left.head)==(neutral.width,neutral.head)
    assert all(left.sizes[k]==neutral.sizes[k] for k in 'BOHV')
    p,q=books
    assert all(0<=y<=x for x,y in books)
    aux=dict(left.sizes,n=neutral.sizes["N"],a=neutral.sizes["A"],d=neutral.sizes["D"],
             u=p[1],v=p[0]-p[1],w=q[1],z=q[0]-q[1])
    alt=multiply(SCH,aux,right.sizes)
    assert all(alt[k]==out[k] for k in 'BOHV')
    assert all(alt[k]>0 for k in LABELS)
    return Gadget(total,alt,main)


def top(a,b,c):
    grouped=multiply(RULES["S3b"],a.sizes,b.sizes,c.sizes)
    terminal=multiply({"top":RULES["K4a"]},*[grouped]*4)["top"]
    return 20*(a.width+b.width+c.width),terminal


def replay(tables):
    separated(BASE)
    separated(SCH,True)
    separated(RULES["S3b"])
    separated({"top":RULES["K4a"]})
    atoms=ten_data(tables["base_c7"])
    measure=contacts(atoms)
    ledger=tables["certificates"]["certificates"]

    def checked(name,value):
        assert value[1]==ledger[name]["value"],name
        return value

    def tagged(g,r):
        return Gadget(g.width,g.sizes,g.head,(r,))

    # The five- and ten-letter inputs have the same split N versus A+D
    # under reversal of the labels. The ordinary products retain parity.
    base=Gadget(1,{k:len(atoms[k]) for k in LABELS},("BPZ",),("5",))
    ten=tagged(combine(base,base),"10")
    oriented=tagged(combine(base.turned(),base),"10")
    opposite=tagged(combine(base,base.turned()),"10")
    plus=checked("C1",(len(atoms["p"])+len(atoms["q"]),len(atoms["q"])))
    assert plus[0]==ten.sizes["B"]+ten.sizes["O"]
    main=tagged(combine(ten,base,ten,(plus,plus)),"h")
    alt=tagged(combine(oriented,base,oriented,(plus,ten.own())),"A")
    flipped=base.turned()
    rev=combine(opposite,flipped,opposite,(ten.own(),plus))
    assert rev.sizes==alt.turned().sizes
    book=checked("C2",measure(("X",)))
    other=checked("C3",measure(("X",),True))
    checked("q15",measure(("h",)))
    g=tagged(combine(ten,base),"X")
    rot=tagged(combine(oriented,base),"X")
    back=tagged(combine(opposite,flipped),"X")
    assert main.sizes==all_size(fifteen("equal"),atoms)
    assert g.sizes==all_size(fifteen("ordinary"),atoms)
    assert {k:alt.sizes[k] for k in "NAD"}==all_size(fifteen("one"),atoms)
    assert rot.own()==g.own()==back.own()

    # Tandon, Theorem 2. Labels are the BPZ letters. Widths count groups
    # of five letters until top() applies the final product.
    n6=combine(g,main,main,(book,book))
    middle=combine(rot,opposite,alt,(book,book))
    n8=combine(back,middle,rev,(other,book))
    rotated=alt.turned()
    left=combine(rot,rotated)
    replacement=combine(rot,rotated,alt,(book,g.own()))
    right=combine(rot,opposite,alt,(book,other)).turned()
    assert left.ref==("X","A")
    j=checked("C4",measure(left.ref))
    n11=combine(left,right,replacement,(j,j)).turned()
    d,m=top(n6,n11,n8)
    assert (d,m)==(500,tables["paper_claims"]["code_sizes"]["eq106_Mstar"])
    print("PASS Tandon",d,len(str(m)),"digits",flush=True)

    # Tang. Rebuild every main product and its alternative with the
    # identical main rows. Each stage's side is measured afresh against
    # the neutral set of the ordinary product at that stage.
    def nested(first,chosen,choices,*chunks):
        *successive,last=chunks
        for part in successive:
            new=combine(first,part)
            variant=combine(first,part,chosen,choices)
            assert new.ref and new.head==variant.head
            q=measure(new.ref)
            first,chosen,choices=new,variant,(q,q)
        return combine(first,last,chosen,choices)

    spec=tables["certificate"]
    expr=[
        ("N<S<G15X,G10,P15X>,G5>","G5"),
        ("N<S<G15AX,G5,P15A8>,G5>","G5"),
        "g1",
        ("N<S<G15AX,sG15AX,P15A5>,sG15AX>","g2"),
        "g3", ("P10A","G5"), "g5",
        ("N<S<G15AX,sG15Ah,P15A8>,sG15Ah>","g6"), "g7",
    ]
    for i,(stage,recipe) in enumerate(zip(spec["gadgets"],expr,strict=True)):
        expected={"name":"g%d"%i}
        if isinstance(recipe,str):
            expected.update(op="sigma",of=recipe)
        else:
            expected.update(op="hetgao",pattern=recipe[0],R=recipe[1])
        assert stage==expected
    assert spec["top"]==dict(rule="S3b",rule_inputs=["Phi(g0)","Phi(g4)","Phi(g8)"],terminal_code="K4a")
    g0=nested(g,main,(book,book),ten,base,base)
    g1=nested(rot,alt,(book,book),base,base,base)
    g3=nested(rot,alt,(book,other),rot.turned(),rot.turned(),g1.turned())
    g7=nested(rot,alt,(book,book),alt.turned(),alt.turned(),alt.turned())
    e,k=top(g0,g3.turned(),g7.turned())
    assert (e,k)==(680,int(spec["M"])) and spec["dimension"]==e and len(str(k))==349
    assert k**d>m**e
    for i,sz,z in [(d,m,3258832620353266309121539051810),
                   (e,k,3258838705444608832377288434426)]:
        assert z**i < sz*10**(30*i) < (z+1)**i
    target=read(ROOT/"matching"/"offers-plan.json")["numerator"]
    assert target**d>m*10**(30*d) and target**e>k*10**(30*e)
    print("PASS Tang",e,len(str(k)),"digits and both exact comparisons",flush=True)
    if "c9" in tables:
        spec=tables["c9"]
        instructions=[
            dict(name="g0",op="hetgao",pattern="N<N<N<S<G15X,G5,P15X>,G5>,G5>,G5>",R="G5"),
            dict(name="g1",op="hetgao",pattern="N<S<G15AX,G5,P15A8>,G5>",R="G5"),
            dict(name="g2",op="hetgao",pattern="N<S<G15DX,G15AX,P15D>,G15AX>",R="g1"),
            dict(name="g3",op="gao",L="sG5",R="G5"),
            dict(name="g4",op="sigma",of="g3"),
            dict(name="g5",op="hetgao",pattern="N<N<N<S<G15AX,G5,P15A5>,G5>,sG10A>,sG10A>",R="g4"),
            dict(name="g6",op="sigma",of="g5"),
        ]
        assert spec["gadgets"]==instructions
        assert spec["top"]==dict(rule="S3b",rule_inputs=["Phi(g0)","Phi(g2)","Phi(g6)"],terminal_code="K4a")
        # The g1 instruction is unchanged. The swap preserves the neutral
        # set and the union of the two one-sided sets at each step.
        r0=nested(g,main,(book,book),base,base,base,base,base)
        r2=nested(back,rev,(other,book),rot,rot,g1)
        r4=oriented.turned()
        r5=nested(rot,alt,(book,other),base,base,r4,r4,r4)
        assert [r0.width,r2.width,r5.width]==[8,15,11]
        f,h=top(r0,r2,r5.turned())
        assert f==spec["dimension"]==680 and h==int(spec["M"]) and len(str(h))==349
        assert h>k and h**e>k**f and target**f>h*10**(30*f)
        digits=30
        lo,hi=3*10**digits,4*10**digits
        while hi-lo>1:
            v=(hi+lo)//2
            if v**f < h*10**(f*digits):
                lo=v
            else:
                hi=v
        assert hi**f>h*10**(f*digits) and lo//10**13==325883916095583330
        print("PASS Röhrig",f,"30-place floor",lo,"digits",len(str(h)),flush=True)
    return {"Tandon":{"dimension":d,"M":str(m)},"Tang":{"dimension":e,"M":str(k)}}


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("inputs",type=Path)
    parser.add_argument("--fetch",action="store_true")
    parser.add_argument("--roehrig", action="store_true", help="also verify the seven-instruction code")
    parser.add_argument("--save",type=Path)
    args=parser.parse_args()
    totals=replay(get(args.inputs,args.fetch,args.roehrig))
    if args.save:
        with args.save.open("x") as out:
            out.write(json.dumps(totals,indent=2)+"\n")
    else:
        assert totals==read(ROOT/"data"/"earlier-powers.json")


if __name__=="__main__":
    main()
