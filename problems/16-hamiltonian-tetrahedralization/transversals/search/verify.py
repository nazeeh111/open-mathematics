"""Certify that no tetrahedralization of either fixture has a straight-line transversal."""
import argparse
from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "obstruction"))
from enumerate import orient

POINTS = [
    (1,-999,-1623), (-1,-997,1620), (1,999,-1616), (0,1004,1616),
    (-997,-1621,-1), (-1003,1614,4), (999,-1615,4), (997,1617,-4),
    (-1622,5,-1000), (1620,3,-1004), (-1618,1,1000), (1622,5,998),
]
COMMON_PATH = [(1,3,10), (1,3,11), (3,7,11), (3,5,7), (3,5,10),
               (5,8,10), (2,5,8), (2,5,7), (2,7,9), (7,9,11),
               (6,9,11), (1,6,11)]
END12 = [(1,4,6), (1,4,10), (4,8,10)]
END11 = [(1,6,10)]


def bits(mask):
    while mask:
        low = mask & -mask
        yield low.bit_length()-1
        mask -= low


class Geometry:
    """Uniform rank-four circuit tests and interior-face incidence, using bit sets."""
    def __init__(self, labels):
        self.labels = labels
        self.cells = list(combinations(labels, 4))
        self.faces = list(combinations(labels, 3))
        determinants = {t: orient(*(POINTS[v] for v in t)) for t in self.cells}
        assert all(determinants.values())
        # On sorted five labels, signed cofactors give the unique affine circuit.
        self.compat = [((1 << len(self.cells))-1) ^ (1 << i) for i in range(len(self.cells))]
        supersets = Counter()
        for i,t in enumerate(self.cells):
            for k in (2,3):
                for s in combinations(t,k):
                    supersets[s] |= 1 << i
        for five in combinations(labels,5):
            positive = tuple(v for i,v in enumerate(five)
                             if (-1)**i * determinants[five[:i]+five[i+1:]] > 0)
            negative = tuple(v for v in five if v not in positive)
            assert sorted((len(positive), len(negative))) == [2,3], "nonextreme input point"
            for left,right in ((positive,negative),(negative,positive)):
                for i in bits(supersets[left]):
                    self.compat[i] &= ~supersets[right]
        self.incident = [supersets[f] for f in self.faces]
        self.hull = set()
        interior_id = {}
        for i,f in enumerate(self.faces):
            signs = {orient(*(POINTS[x] for x in f), POINTS[v]) > 0 for v in labels if v not in f}
            if len(signs) == 1:
                self.hull.add(f)
            else:
                interior_id[f] = i
        self.interior = [sum(1 << interior_id[f] for f in combinations(t,3) if f in interior_id)
                         for t in self.cells]
        assert len(self.hull) == 2*len(labels)-4

    def path_witness(self):
        path = COMMON_PATH + (END12 if len(self.labels) == 12 else END11)
        assert len(path) == len(set(path))
        assert set(path) == {f for f in self.hull if 0 not in f}
        assert all(len(set(a) & set(b)) == 2 for a,b in zip(path,path[1:]))
        return [(0,*f) for f in path]

    def choices(self, eligible, exposed):
        # Fewest compatible incident cells first. Choosing a face deterministically
        # means that each finished triangulation can arise only once at its root.
        best = None
        for f in bits(exposed):
            choices = eligible & self.incident[f]
            if not choices:
                return 0
            if best is None or choices.bit_count() < best.bit_count():
                best = choices
        return best


class LinkCuts:
    def __init__(self, geometry):
        labels = geometry.labels
        self.labels = labels
        self.rows = {}
        for v in labels:
            others = [w for w in labels if w != v]
            all_other = sum(1 << w for w in others)
            choices = set()
            for i,j in combinations(others,2):
                positive = sum(1 << k for k in others if k not in (i,j) and
                               orient(POINTS[v],POINTS[i],POINTS[j],POINTS[k]) > 0)
                for a,b in product((0,1), repeat=2):
                    mask = positive | (a << i) | (b << j)
                    choices.add(min(mask, all_other ^ mask))   # orientation is irrelevant locally
            self.rows[v] = sorted(choices)
            assert len(choices) == 1+len(others)*(len(others)-1)//2
        self.initial = {v:(1 << len(self.rows[v]))-1 for v in labels}
        self.allowed = []
        for t in geometry.cells:
            tests = []
            for v in t:
                others = sum(1 << w for w in t if w != v)
                passes = sum(1 << i for i,mask in enumerate(self.rows[v])
                             if 0 < (mask & others) < others)
                tests.append((v,passes))
            self.allowed.append(tests)
        self.opposite = {}
        for v in labels:
            for i,j in combinations([w for w in labels if w != v],2):
                self.opposite[v,i,j] = sum(1 << k for k,mask in enumerate(self.rows[v])
                                           if ((mask >> i) ^ (mask >> j)) & 1)

    def extend(self, domains, index):
        next_domains = domains.copy()
        for v,allowed in self.allowed[index]:
            next_domains[v] &= allowed
            if not next_domains[v]:
                return None
        return next_domains

    def violating_triple(self, domains):
        for tri in combinations(self.labels,3):
            parity = 0
            for v in tri:
                i,j = [w for w in tri if w != v]
                available = domains[v]
                opposite = available & self.opposite[v,i,j]
                if opposite == available:
                    parity ^= 1
                elif opposite:
                    break   # this vertex does not force a correlation
            else:
                if parity == 0:
                    return tri
        return None


def verify(n, full_count=False):
    labels = tuple(v for v in range(12) if n == 12 or v != 4)
    geometry = Geometry(labels)
    cuts = LinkCuts(geometry)
    stats = Counter()
    def search(eligible, exposed, domains):
        if not exposed:
            stats["all_links_pass"] += 1
            if cuts.violating_triple(domains) is None:
                raise ValueError("found a triangulation not ruled out by the certificate")
            stats["parity_conflict"] += 1
            return
        for i in bits(geometry.choices(eligible,exposed)):
            reduced = cuts.extend(domains,i)
            if reduced is not None:
                search(eligible & geometry.compat[i], exposed ^ geometry.interior[i], reduced)

    for i in range(len(geometry.cells)):
        eligible = geometry.compat[i] & ~((1 << (i+1))-1)
        reduced = cuts.extend(cuts.initial, i)
        if reduced is not None:
            search(eligible, geometry.interior[i], reduced)
    assert stats["all_links_pass"] == {11:107,12:31}[n]
    print(n, "vertices,", stats["all_links_pass"], "survive link tests,",
          stats["parity_conflict"], "have a parity conflict")
    print("Hamiltonian pulling order:", geometry.path_witness())
    if full_count:
        # Independent of all vertex-link constraints. Each (remaining cells,
        # exposed interior faces) state has the same number of completions.
        @lru_cache(maxsize=400000)
        def count(eligible,exposed):
            if not exposed:
                return 1
            return sum(count(eligible & geometry.compat[i],exposed ^ geometry.interior[i])
                       for i in bits(geometry.choices(eligible,exposed)))
        total = sum(count(geometry.compat[i] & ~((1 << (i+1))-1), geometry.interior[i])
                    for i in range(len(geometry.cells)))
        print("All tetrahedralizations:", total, flush=True)
        count.cache_clear()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--vertices", choices=(11,12), type=int)
    parser.add_argument("--full-count", action="store_true")
    args = parser.parse_args()
    for n in ([args.vertices] if args.vertices else [11,12]):
        verify(n, args.full_count)
