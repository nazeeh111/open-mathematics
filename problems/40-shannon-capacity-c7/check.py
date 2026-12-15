"""Replay the final witness, all recorded comparisons, and encoder controls."""
from itertools import combinations
from random import Random
import json
from verify import Grammar, physical_rows
from verify import (DATA, SEED, check, read, turn, mask, factor, unpack, verify,
                    physical, separated_rows, near, histogram, book_counts, combine)
from encode import Encoder
from preceding import preceding, earlier, replay, initial as initial_witness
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


def reverse_controls(doc):
    """Reversing either directed comparison would certify a false statement."""
    points=doc['factors']
    def member(tag,row,word):
        blocks=doc['books'][tag][row]
        check(all(x in {turn(y) for y in points[z]}
                  for x,z in zip(word,blocks,strict=True)), 'contact membership')
        p=1
        for x in word:
            p=combine(p,mask(x))
        return bool(p&1)
    for k,i,u,j,v in [
        ('3',3,(4892,16400,6110),87,(4892,13957,8505)),
        ('4',3,(4892,6110,12585,2400),4,(4892,8505,15287,2743))]:
        check(member(k,i,u) and not member(k+',alt',j,v),'contact roles')
        check(all(near(1<<x)>>y&1 for x,y in zip(u,v,strict=True)), 'reverse contact')


def placements(doc,report):
    check(doc['links']==[[str(i),str(i)+',alt'] for i in range(3,7)], 'links')
    reverse_controls(doc)
    sizes={}
    for t,s,h,n in report['copy_summary']:
        u=sizes.setdefault(s,[0,0,0])
        u[0]+=1
        u[1]+=h
        u[2]+=n
    check(sizes=={0:[8,33,6370],3:[4,14,4939],7:[8,19,6370],
                  2:[4,4,8722],1:[2,0,32],4:[2,0,698],8:[4,6,516],
                  6:[7,206,18409]},'terminal placement summary')
    check(sum(z[2] for z in sizes.values())==46056,'number of positions')
    check(len(doc['copies'])==39 and sum(z[1] for z in sizes.values())==282,
          'instructions')
    t,d,edits,rows=doc['copies'][12]
    check((t,d,len(edits),rows[:2])==(10,0,6,[578,579]),'copy example')
    reject(Grammar,report['side_counts'],[],None,[],[[t,d,[],[rows[0]]*2]])
    reject(Grammar,report['side_counts'],[],None,[],[[t,d,[],[22001]]])


def main():
    doc = read(DATA / "code.json.gz")
    report = verify(*unpack(doc), doc["M"], doc["lower"], doc["switches"],
                    doc["variants"], doc["links"], doc["copies"])
    check(json.loads(json.dumps(report)) == read(DATA / "verified.json"), "report")
    placements(doc,report)
    initial_witness(doc,report['side_counts'])
    changes=doc["switches"]
    check(len(changes)==43,"number of substitutions")
    initial=Grammar(report["side_counts"])
    base=initial.mass
    decimal=3258840795535938242799773966346
    check(decimal**700 < base*10**21000 < (decimal+1)**700,"rate before substitutions")
    middle=Grammar(report["side_counts"],changes).mass
    before=3258840827669264950321601070159
    check(before**700 < middle*10**21000 < (before+1)**700,"rate with ordinary substitutions")
    stage=Grammar(report["side_counts"],changes,doc["variants"],doc["links"]).mass
    pivot=3258840828731223554563197773125
    check(pivot**700 < stage*10**21000 < (pivot+1)**700,"rate before row changes")
    old_count=preceding(doc,report['side_counts'])
    check(base**700 < middle**700 < old_count**700 < stage**700 < int(doc["M"])**700,
          "successive gains")
    interim = earlier(doc,report['side_counts'])
    check(old_count**700 < interim**700 < int(doc["M"])**700, 'earlier row placement')
    placement = replay(doc,report['side_counts'],'placement')
    check(placement['copies'][:25]==read(DATA/'earlier.json.gz')['copies'], 'old copy prefix')
    mid = Grammar(report['side_counts'],changes,doc['variants'],placement['links'],placement['copies'][:29])
    m = int(doc["M"])
    check(interim**700 < mid.mass**700 < int(placement['M'])**700 < m**700,'last gains')
    a = 3258840853778987864266769119550
    check(a**700 < mid.mass*10**21000 < (a+1)**700, 'two new columns')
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
    check({k:len(v) for k,v in variants.items()}=={"3,alt":104,"4,alt":18},"variant counts")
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
    check(levels=={("3,alt",55,0):[1,1],("4,alt",55,0):[3,3],
                   ("3,alt",80,45):[22,15],("3,alt",175,0):[5,3],
                   ("3,alt",175,85):[37,20],("4,alt",175,120):[8,4]},"variant table")
    check(len({tuple(p) for p in combined})==165,"distinct addresses")
    check(max(simultaneous([p[1:] for p in combined if p[0]==t]) for t in
              {p[0] for p in combined})==2,"nonlinear substitutions")
    t,*a=variants["3,alt"][0]
    reject(initial.substitute,initial.tokens[t],[(a,"4,alt")])
    reject(initial.substitute,initial.tokens[t],[(a,None),(a,"3,alt")])
    # The four cuts sacrifice total mass to enlarge the outside part.
    for k,dj,dq in [("3",2048,46976),("4",2084864,39486400),
                    ("5",1416904704,22582906880),("6",801656004608,10932089920448)]:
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

    du = read(DATA / 'du.json')
    e,k = du['dimension'],int(du['M'])
    v = int(du['lower'].replace('.',''))
    check(e==700 and v**e < k*10**(40*e) < (v+1)**e,'Du bracket')
    check(m**e > k**700 and old_count**e > k**700 and k**length > m0**e,
          'cross powers for Du')
    # For Kawane only the reported integer is available locally.
    claim=read(DATA / 'reported-kawane.json')
    e,k = claim['dimension'],int(claim['M'])
    v=int(claim['lower'].replace('.',''))
    check(e==700 and v**e<k*10**(30*e)<(v+1)**e, 'reported bracket')
    for name,sign in [('x002',1),('ahmed',-1)]:
        other=old[name]
        check(sign * (k**other['dimension'] - int(other['M'])**e)>0, 'reported order '+name)
    check(m**e>k**700, 'reported comparison')
    reject(physical_rows,[(0,),(6,)],[(0,),(1,)])
    reject(physical_rows,[(2,)],[(0,0),(0,0)])
    physical_rows([(0,),(6,),(2,)],[(0,0),(1,2)])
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
