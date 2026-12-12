"""Replay the final witness, all recorded comparisons, and encoder controls."""
from itertools import combinations
from random import Random
import json
from verify import Grammar
from verify import (DATA, SEED, check, read, turn, mask, factor, unpack, verify,
                    physical, separated_rows, near, histogram, book_counts)
from encode import Encoder
from residual import partition


def reject(fn, *args):
    try:
        fn(*args)
    except ValueError:
        return
    raise RuntimeError("accepted invalid input")


def example():
    # This is a fixed historical example. It remains testable if a later
    # book uses a different factor dictionary or orders its products anew.
    d = read(DATA / "example.json.gz")
    fs = [factor(f) for f in d["factors"]]
    rows = d["books"]["6"]
    check(len(rows) == 582 and d["row"] == 463 and d["column"] == 3,
          "source for the conditional exchange")
    book_counts(fs,rows,6)
    check(d["restrictions"] == [2,20,22,23,17], "worked example identifiers")
    cuts = [fs[i] for i in d["restrictions"]]
    u = [fs[i] for i in rows[d["row"]]]
    col = d["column"]
    original = u[:col]+u[col+1:]
    check([len(f) for f in original] == [8,19,322,8,359], "control lengths")
    check(all(set(c) <= set(f) for c,f in zip(cuts,original,strict=True)),
          "conditioning sets")
    x,y = d["drop"],d["add"]
    check((x,y) == (10219,12277) and x in u[col] and y not in u[col], "target change")
    physical(factor((set(u[col])-{x}) | {y}))
    fresh = cuts[:col]+[(y,)]+cuts[col:]
    for i,row in enumerate(rows):
        if i != d["row"]:
            check(any(not (physical(a)[0] & physical(fs[z])[1])
                      for a,z in zip(fresh,row,strict=True)), "external row conflict")
    check(list(map(histogram,cuts)) == [(0,2,6,0), (0,4,0,0), (0,206,0,0),
                                       (0,0,2,0), (0,265,21,0)], "exchange factors")
    check((mask(turn(x)),mask(turn(y))) == (3,2), "exchange parity")
    check(4*206*2*(6*265+2*21) == 2689536, "exchange gain")


def main():
    doc = read(DATA / "code.json.gz")
    report = verify(*unpack(doc), doc["M"], doc["lower"], doc.get("switches",[]), doc.get("variants"))
    check(json.loads(json.dumps(report)) == read(DATA / "verified.json"), "report")
    changes=doc["switches"]
    check(len(changes)==43,"number of substitutions")
    initial=Grammar(report["side_counts"])
    base=initial.mass
    decimal=3258840795535938242799773966346
    check(decimal**700 < base*10**21000 < (decimal+1)**700,"rate before substitutions")
    middle=Grammar(report["side_counts"],changes).mass
    before=3258840827669264950321601070159
    check(before**700 < middle*10**21000 < (before+1)**700,"rate with ordinary substitutions")
    check(base**700 < middle**700 < int(doc["M"])**700,"successive gains")
    observed={}
    for token,*address in changes:
        s=initial.tokens[token]
        check(initial.widths[s]==175 and len(address)%2==0,"token width")
        offset=0
        for a,b in zip(address[::2],address[1::2],strict=True):
            r=initial.rows[s][a]
            offset+=sum(initial.widths[c] for c in r[:b])
            s=r[b]
        kind,name=initial.leaves[s]
        v=observed.setdefault((offset,int(name)),[0,0])
        v[("outside","inside").index(kind)]+=1
    check(observed=={(0,2):[9,5],(0,3):[4,2],(0,4):[4,2],
                     (40,6):[4,1],(120,3):[8,4]},"switch table")
    check([5,11,1,0,0,2,0] in changes,"switch example")
    reject(initial.substitute,initial.tokens[5],[([11,1,0,0,2,0], None)]*2)
    reject(initial.substitute,initial.tokens[5],[([11,1], None)])
    def simultaneous(paths):
        if not paths:
            return 0
        if not paths[0]:
            check(len(paths)==1,"overlapping switch paths")
            return 1
        children={}
        for a,b,*tail in paths:
            children.setdefault(a,{}).setdefault(b,[]).append(tail)
        return max(sum(simultaneous(parts) for parts in cols.values())
                   for cols in children.values())
    marks={t:simultaneous([p[1:] for p in changes if p[0]==t])
           for t in {p[0] for p in changes}}
    check(marks==dict.fromkeys([5,67,71,72,73,74],1),"switch additivity")
    variants=doc["variants"]
    check({k:len(v) for k,v in variants.items()}=={"3,alt":100,"4,alt":12},"variant counts")
    combined=list(changes)
    levels={}
    for key,paths in variants.items():
        combined.extend(paths)
        for token,*address in paths:
            s=initial.tokens[token]
            width=initial.widths[s]
            offset=0
            for a,b in zip(address[::2],address[1::2],strict=True):
                r=initial.rows[s][a]
                offset+=sum(initial.widths[c] for c in r[:b])
                s=r[b]
            kind,name=initial.leaves[s]
            check(key==name+",alt","variant label")
            v=levels.setdefault((key,width,offset),[0,0])
            v[("outside","inside").index(kind)]+=1
    check(levels=={("3,alt",55,0):[1,1],("3,alt",80,45):[23,16],
                   ("3,alt",175,85):[38,21],("4,alt",175,120):[8,4]},"variant table")
    check(len({tuple(p) for p in combined})==155,"distinct addresses")
    check(max(simultaneous([p[1:] for p in combined if p[0]==t]) for t in
              {p[0] for p in combined})==2,"nonlinear substitutions")
    t,*a=variants["3,alt"][0]
    reject(initial.substitute,initial.tokens[t],[(a,"4,alt")])
    reject(initial.substitute,initial.tokens[t],[(a,None),(a,"3,alt")])
    # The two cuts sacrifice total mass to enlarge the outside part.
    for k,dj,dq in [("3",2048,46976),("4",2084864,39486400)]:
        j,q=report["side_counts"][k]
        check(tuple(report["side_counts"][k+",alt"])==(j-dj,q+dq),"trade-off")
    old = read(DATA / "replays.json")
    check(old[next(reversed(old))]["M"] == read(DATA / "comparison.json")["M"], "wrong comparator")
    prev, length = 134753, 10
    for name, entry in old.items():
        k, e = int(entry["M"]), entry["dimension"]
        check(k ** length > prev ** e, "nonincreasing replay at "+name)
        prev, length = k, e
        check(int(doc["M"]) ** e > k ** report["dimension"], "failed comparison "+name)
        p = int(entry["lower"].replace(".", ""))
        check(p**e < k * 10**(30*e) < (p+1)**e, "prior bracket")
    check(int(doc["M"])**10 > 134753**700, "length-ten comparison")
    first = read(DATA / "first.json")
    m0 = int(first["M"])
    check(length == first["dimension"] == 700, "predecessor dimensions")
    check(int(doc["M"])**700 > m0**700 > prev**700, "predecessor comparison")
    b = int(first["lower"].replace(".", ""))
    check(b**700 < m0*10**21000 < (b+1)**700, "first code bracket")

    # Critical orientation test. Without the prescribed turn these three
    # points all meet N, and in particular a specific word of NNN.
    raw, nnn = (16580,16580,15730), (1789,1789,1323)
    check(all(x in SEED[0] for x in raw) and all(x in SEED[1] for x in nnn), "seed")
    check(all((near(1<<x)>>y)&1 for x,y in zip(raw,nnn)), "raw control")
    check([mask(turn(x)) for x in raw] == [1,1,2], "orientation")
    check(first["side_counts"]["3"] == [49496015,12847295], "prior projection")
    example()
    partition()
    reject(physical,(0,1))
    reject(physical,(0,6))
    reject(physical,(0,0))
    reject(physical,(16807,))
    reject(separated_rows,[(1,2),(1,2)],lambda a,b:a!=b)
    reject(separated_rows,[(1,2),(2,)],lambda a,b:a!=b)

    enc=Encoder()
    reject(enc.word,-1)
    reject(enc.word,enc.size)
    rng=Random(700)
    transitions=enc.ends[enc.g.root]
    ranks={0,1,enc.size-2,enc.size-1}
    for p in rng.sample(transitions[:-1],32):
        ranks.update((p-1,p))
    ranks.update(rng.randrange(enc.size) for _ in range(50))
    words=[enc.word(i) for i in sorted(ranks)]
    for x,y in combinations(words,2):
        check(any((a-b)%7 in {2,3,4,5} for a,b in zip(x,y,strict=True)), "encoder sample")
    print("PASS",report["lower"],"full implicit separation, cross powers, orientation and",
          len(words),"sampled messages")


if __name__=="__main__":
    main()
