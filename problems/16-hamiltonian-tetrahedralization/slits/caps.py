"""Independent incidence checks of the six-sided construction, without coordinates.

The angle, support and orientation arguments are the written proof's responsibility.
This file verifies the actual listed orders and interfaces. It uses no geometric
or graph libraries and leaves the inputs unchanged.
"""

from collections import Counter
from itertools import combinations, permutations
from pathlib import Path
import re

if not __debug__:
    raise RuntimeError("Use an interpreter with assertions enabled.")

F = frozenset
HERE = Path(__file__).resolve().parent


def boundary(cells):
    assert all(len(t)==4 for t in cells)
    assert len(set(cells))==len(cells)
    faces = Counter(t-{v} for t in cells for v in t)
    assert set(faces.values()) <= {1,2}
    return {f for f in faces if faces[f]==1}


def order(path, old, start="pAC", end="pDE"):
    assert boundary(path)==boundary(old)
    assert F(start)<=path[0] and F(end)<=path[-1]
    assert all(len(a&b)==3 for a,b in zip(path,path[1:]))


def pairs(word):
    return zip(word,word[1:])


def original(chain):
    return [F("px"+a+b) for a,b in pairs("ACDEB")]+[
        F("p"+t+v+w) for v,w in pairs(chain) for t in "AB"]


def triangulations(word):
    if len(word)==2:
        yield ()
    for i in range(1,len(word)-1):
        root = F(word[0]+word[i]+word[-1])
        for l in triangulations(word[:i+1]):
            for r in triangulations(word[i:]):
                yield (root,)+l+r


# Triangle order, root index, kept indices and order label in Table 1.
TABLE = {
    "ACB CDB DEB": [(2,"2","a"),(3,"3","b")],
    "ACB CEB CDE": [(3,"3","c")],
    "AEB ACE CDE": [(3,"3","d")],
    "ACY CDY DEY EBY": [(2,"23","e"),(3,"23","e"),(4,"34","f")],
    "ACY CDY DBY DEB": [(2,"23","g"),(3,"34","f"),(4,"34","f")],
    "ACY CEY CDE EBY": [(3,"23","e")],
    "ACY CBY CDB DEB": [(2,"23","g"),(3,"23","g"),(4,"","I")],
    "ACY CBY CEB CDE": [(4,"","I")],
    "AEY ACE CDE EBY": [(3,"","II")],
}


def small():
    tex = (HERE.parent/"parallel-passages.tex").read_text()
    # Read the seven actual orders printed in the manuscript.
    lines = re.findall(r"\\text\{\(([a-g])\)\}\\quad&\s*([^\n]*)",tex)
    assert len(lines)==7
    routes = {k:re.findall(r"\b(?:[ACDEBYpx]{4}|L)\b",v) for k,v in lines}
    n = 0
    for rim in ("ACDEB","ACDEBY"):
        sets = list(triangulations(rim))
        assert len(sets)==(5 if len(rim)==5 else 14)
        expected = set()
        for ts in sets:
            ears = {v for v in rim if sum(v in f for f in ts)==1}
            if ears&set("CY"):
                continue
            for r in ts:
                if "A" in ears and "A" in r:
                    continue
                if "D" in ears and "D" not in r:
                    continue
                expected.add((F(ts),r))
        seen = set()
        for name,rows in TABLE.items():
            if ("Y" in name)!=("Y" in rim):
                continue
            ts = [F(t) for t in name.split()]
            for i,indices,key in rows:
                seen.add((F(ts),ts[i-1]))
                if not indices:
                    assert key in {"I","II"}
                    continue
                pieces = [ts[int(v)-1] for v in indices]
                assert ts[i-1] in pieces
                if "Y" in rim:
                    assert any("Y" in t for t in pieces)
                outline = Counter(t-{v} for t in pieces for v in t)
                assert len(pieces)==1 or 2 in outline.values()
                top = [t|F("px") for t,d in outline.items() if d==1]
                top += [t|{w} for t in ts if t not in pieces for w in "px"]
                for length in range(2,10):
                    chain = "x"+"12345678"[:length-1]+"Y"
                    if "Y" in rim:
                        low = [F("xA"+a+b) for a,b in pairs(chain[1:])][::-1]
                        low += [F("xB"+a+b) for a,b in pairs(chain[1:])]
                    else:
                        low = [F("pABY")]+[F("AB"+a+b) for a,b in pairs(chain)][::-1]
                    route = routes[key]
                    pos = route.index("L")
                    path = [F(c) for c in route[:pos]]+low+[F(c) for c in route[pos+1:]]
                    assert Counter(path)==Counter(top+low)
                    order(path,original(chain))
                    n += 1
        assert seen==expected
    assert n==104
    return n


def returns(chain):
    return ([F("pA"+a+b) for a,b in pairs(chain)] +
            [F("pB"+a+b) for a,b in pairs(chain)][::-1])


def reduction(chain):
    """Return the lower order with first contact on the A row."""
    t = chain[0]
    return ([F("A"+t+a+b) for a,b in pairs(chain[1:])][::-1]+
            [F("B"+t+a+b) for a,b in pairs(chain[1:])])


def four(apex,site,rim,entry,exit_):
    """All spanning orders of the two-layer quadrilateral substitutions."""
    orig = [F(apex+site+u+v) for u,v in pairs(rim+rim[:1])]
    for ts in triangulations(rim):
        cells = [t|{p} for t in ts for p in (apex,site)]
        assert boundary(orig)==boundary(cells)
        for perm in permutations(cells):
            if F(entry)<=perm[0] and F(exit_)<=perm[-1] and all(
                len(a&b)==3 for a,b in pairs(perm)):
                yield list(perm)


def crossing(chain,j,r,s,u):
    y,z = chain[j-1:j+1]
    if j==1:
        return [F("x"+r+u+z),F("x"+s+u+z)]
    prefix = reduction(chain[:j])
    if r=="B":
        prefix.reverse()
    return [F(r+u+y+z),F("x"+r+u+y)]+prefix+[F("x"+s+u+y),F(s+u+y+z)]


def special():
    n = 0
    for length in range(2,10):
        chain = "x"+"12345678"[:length-1]+"d"
        base = original(chain)
        for j in range(1,len(chain)):
            y,z = chain[j-1:j+1]
            saved = crossing(chain,j,"A","B","C")
            suffix = reduction("C"+chain[j:])
            t = len(suffix)//2
            q = [F("pACd")]+suffix[:t]+saved+suffix[t:]+[F("pBCd")]
            cases = list(four("p","x","CDEB","pCB","pDE"))
            assert cases
            for p in cases:
                order(q+p,base)
                n += 1
            if j>2:
                q = [F("pAC"+y)]+returns(chain[j-1:])
                q.extend(F(t+y) for t in ("pEB","pEx","xEB"))
                q += reduction(chain[:j])[::-1]
                q.extend([F("xAC"+y),F("pCx"+y),F("pCDx"),F("pDEx")])
                order(q,base)
                n += 1
            else:
                start = [F("pAE"+z)]+returns(chain[j:])+[F("pBE"+z)]
                if j==1:
                    low = [crossing(chain,j,"B","A","E")]
                else:
                    low = list(four("E",y,"BxA"+z,"EB"+z,"EAx"))
                    assert low
                for l in low:
                    w = start+l
                    order([F("pACE")]+w+[F("xACE"),F("xCDE"),F("pCDE")],base)
                    order([F("pACD"),F("xACD"),F("xADE")]+w[::-1]+[F("pADE")],base)
                    n += 2
    return n


if __name__ == "__main__":
    print("table orders",small())
    print("exceptional orders",special())
