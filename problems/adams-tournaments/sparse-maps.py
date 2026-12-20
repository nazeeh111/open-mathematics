"""Record deletion, central reconnections and the two-step repair.

All routines below run in standard Python with assertions enabled.
The table is checked by constructing labelled paths and successor maps.
"""
from collections import Counter
from itertools import permutations, product
from math import factorial
from random import Random

if not __debug__:
    raise RuntimeError("Enable assertions")


def edges(cycle):
    return list(zip(cycle,cycle[1:]+cycle[:1]))


def rotate(word,start):
    i = word.index(start)
    return word[i:]+word[:i]


def components(succ):
    assert set(succ)==set(succ.values())
    pieces, seen = [], set()
    for x in succ:
        if x in seen:
            continue
        piece = []
        v = x
        while v not in seen:
            piece.append(v)
            seen.add(v)
            v = succ[v]
        assert v==x
        pieces.append(piece)
    return pieces


TABLE = {
    "ab":"yb ax bs pa",
    "AB":"yB Ax Bs pA",
    "dC":"yC ds Cx pd",
    "cdB":"yB cx ds Bc pd",
    "aDB":"yB ax Da Bs pD",
    "aBD":"yB ax BD Ds pa",
    "BDA":"yB BA Ds Ax pD",
    "CDB":"yC Cx DB Bs pD",
    "DCB":"yC DB Cx Bs pD",
    "DBC":"yC DB Bs Cx pD",
    "cDB":"yB cx Dc Bs pD",
}
CROSS = {key:internal for key,internal in zip(
    TABLE,["","","","Bc","Da","BD","BA","DB","DB","DB","Dc"],strict=True)}


def central():
    tests = 0
    for key,line in TABLE.items():
        actual = [t for t in key if t.isupper()]
        virtual = [t for t in key if t.islower()]
        links = line.split()
        assert len(set(key.upper()))==len(key)
        assert set(links) <= set(["yB","Ax","Bs","pA","yC","Cx","Ds","pD",
                                  "yb","ax","bs","pa","yc","cx","ds","pd",CROSS[key]])
        for lengths in product(range(4),repeat=1+len(actual)):
            old = ["x","s"]
            for i,t in enumerate(actual+["p"]):
                old.extend((i,h) for h in range(lengths[i]))
                if t!="p":
                    old += [t,t+"'"]
            old += ["p","y"]
            def head(t):
                return t+"'" if t in actual else t
            succ = dict(edges(old))
            succ["x"]="y"
            for a,b in links:
                succ[a]=head(b)
            assert set(succ)==set(old+virtual)
            assert len(components(succ))==1
            assert succ["x"]=="y"
            # Give each new edge its recorded role, then restore the path.
            for t in virtual:
                del succ[t]
            for t in actual:
                succ[t]=head(t)
            succ.update(x="s",p="y",y="x")
            assert succ==dict(edges(old))
            tests += 1
    print("central rows",len(TABLE),"labelled path tests",tests)


def select(order):
    # Only the seven-band case. The two C cuts are absent if virtual.
    where = order.index
    if any(where(a)<where(b) for a in (1,6) for b in (2,7)):
        return "AB"
    if where(6)<where(4):
        order = [8-u for u in reversed(order)]
        where = order.index
    if where(4)<where(2):
        if 3 not in order:
            name = "cDB"
        else:
            name = "".join({2:"B",3:"C",4:"D"}[e] for e in order if e in (2,3,4))
        assert CROSS[name] in ("DB","Dc")
        return name
    if where(4)<where(1):
        assert where(2)<where(4)<where(1)
    else:
        assert where(7)<where(4)<where(6)
    assert CROSS["BDA"]=="BA"
    return "BDA"


def coverage():
    # Verify the case split on the actual/virtual choices.
    small = Counter()
    for a,b,c,d in product((False,True),repeat=4):
        if not a and not b:
            small["ab"] += 1
            continue
        if not b:
            a,b = b,a
        assert b
        if not d:
            small["dC" if c else "cdB"] += 1
        elif not a:
            small["aDB/aBD"] += 1
        else:
            small["actual A,B,D"] += 1
    print("status choices",sorted(small.items()))
    hit = Counter()
    for labels in (list(range(1,8)),[1,2,4,6,7]):
        for p in permutations(labels):
            hit[select(p)] += 1
    assert sum(hit.values())==factorial(7)+factorial(5)
    print("seven bands",sorted(hit.items()))


def repair():
    # Make a closed word with four kinds of vertices in each block.
    # Every block has a long descent, run in the lower shore, short
    # rise through the center, then a run in the upper shore.
    pairs = repairs = 0
    for m in range(5,12):
        cycle = list(range(4*m))
        for i in range(2,4*m,4):
            for j in range(0,4*m,4):
                succ = dict(edges(cycle))
                succ[i],succ[j] = succ[j],succ[i]
                a,b = components(succ)
                if min(len(a),len(b))<3:
                    continue
                pairs += 1
                for v in a:
                    if v%4 or v==j:
                        continue
                    for w in b:
                        if w%4 or w==j:
                            continue
                        out = succ.copy()
                        out[v],out[w] = out[w],out[v]
                        assert len(components(out))==1
                        out[v],out[w] = out[w],out[v]
                        old = next(x for x in out if out[x]==i+1)
                        out[i],out[old] = out[old],out[i]
                        assert out==dict(edges(cycle))
                        repairs += 1
    print("short rise splits",pairs,"repaired and inverted",repairs)

def flatten(records):
    return [x for pair in records for run in pair for x in run]


def shuffle():
    trials = 0
    outcomes = Counter()
    rng = Random(418317).random
    k = 32
    cap = 3*k
    radius = 3*cap
    for _ in range(192):
        def run(i):
            height = [4,8,13,17,20,25][int(6*rng())]
            layers = list(range(height,2,-1))+[0]
            if rng()<0.5:
                layers = [1,2]+layers
            return [-(1+i+k*t) for t in layers]
        original = [(run(t),[-x for x in reversed(run(t))]) for t in range(k)]
        true = flatten(original)
        assert len(true)==len(set(true))
        assert max(b-a for a,b in edges(true))<=cap
        # Protect the rise in record zero. Test both mark conventions.
        for formal in (False,True):
            wrong = (-1,1) if formal else None
            rises = {(a,b) for a,b in edges(true) if a<b and (a,b)!=wrong}
            def beats(x,y):
                return (x,y) in rises if x<y else x>y and (y,x) not in rises
            assert all(beats(x,y)==((x,y)!=wrong) for x,y in edges(true))

            def merge(donor,receiver,dual):
                ok = (lambda a,b: beats(b,a)) if dual else beats
                assert ok(donor[-1],receiver[-1])
                assert abs(donor[-1])<=cap
                split = next((j for j,x in enumerate(receiver) if abs(x)>radius),
                             len(receiver))
                outcomes[("no suffix" if split==len(receiver) else
                          "empty prefix" if not split else "both")] += 1
                left,right = list(donor),receiver[:split]
                joint = []
                while left and right:
                    if ok(left[-1],right[-1]):
                        joint.append(right.pop())
                    else:
                        joint.append(left.pop())
                word = left+right+joint[::-1]+receiver[split:]
                assert word[-1]==receiver[-1] and word[0] in (donor[0],receiver[0])
                # The only information about provenance recorded for the
                # inverse is a bit on each near letter.
                return word,[x in donor for x in word if abs(x)<=radius]

            def inverse(word,tail,flags):
                stop = next((z for z in range(word.index(tail)+1,len(word))
                             if abs(word[z])>radius),len(word))
                colors = iter(flags)
                keep,free = [],[]
                for z,x in enumerate(word):
                    from_donor = next(colors) if abs(x)<=radius else z<stop
                    (free if from_donor else keep).append(x)
                assert free[-1]==tail
                return free,keep

            # These separated indices give the required directions on
            # the two tournaments of ends. All new inter-record joins
            # are downward between records of distinct residues.
            i = 5+int(2*rng())
            j,l,t = sorted((12,18,24),key=lambda _:rng())
            a,b = original[i]
            c,z = merge(a,original[j][0],False)
            d,h = merge(b[::-1],original[l][1][::-1],True)
            items = list(original)
            items[j],items[l] = (c,items[j][1]),(items[l][0],d[::-1])
            items[i+1],items[t] = items[t],items[i+1]
            del items[i]
            target = flatten(items)
            assert set(target)==set(true) and len(target)==len(true)
            assert all(beats(x,y)==((x,y)!=wrong) for x,y in edges(target))
            assert sum(x<0<y for x,y in edges(target))==k-1

            # Recut from the marked record. The missing rise and
            # the two swapped slots are the only other data besides bits.
            idx = target.index(-1)
            while target[idx-1]<0:
                idx -= 1
            start = target[idx]
            records = []
            for label in rotate(target,start):
                if label<0 and (not records or records[-1][1]):
                    records.append(([],[]))
                records[-1][int(label>0)].append(label)
            assert records==items
            a0,b0 = a[-1],b[0]
            ja = next(idx for idx,pair in enumerate(records) if a0 in pair[0])
            lb = next(idx for idx,pair in enumerate(records) if b0 in pair[1])
            u,v = inverse(records[ja][0],a0,z)
            r,s = inverse(records[lb][1][::-1],b0,h)
            records[ja] = (v,records[ja][1])
            records[lb] = (records[lb][0],s[::-1])
            records[i],records[t-1] = records[t-1],records[i]
            records.insert(i,(u,r[::-1]))
            assert records==original
            trials += 1
    print("full record inversions",trials,"prefix cases",sorted(outcomes.items()))


if __name__=="__main__":
    central()
    coverage()
    repair()
    shuffle()
