"""Independent graph-distance tests and certificate mutations."""
from copy import deepcopy
from fractions import Fraction
from itertools import combinations
import json
from pathlib import Path
import unittest

from check_panel import verify
import family
import panel
import solve


def neighborhood(graph,x,r):
    seen = {x}
    boundary = {x}
    for _ in range(r):
        boundary = {v for u in boundary for v in graph[u]}-seen
        seen.update(boundary)
    return seen


def mask(t):
    return sum(1<<i for i in t)


class PanelTests(unittest.TestCase):
    def test_coverage(self):
        for m in range(3,8):
            n,k = 2*m-1,m-1
            a = m-2
            blocks = {mask(t) for t in combinations(range(n),m)}
            for g in (2,3):
                edges = panel.retained(m,a,g)
                tests = panel.links(m,a,edges,g)
                graph = {b:set() for b in blocks}
                for j,s in edges:
                    x,y = s|(1<<a),s|(1<<j)
                    graph[x].add(y)
                    graph[y].add(x)
                hit = set()
                for j,u,v in tests:
                    self.assertEqual((u&~v).bit_count(),k//2)
                    self.assertEqual((v&~u).bit_count(),k//2)
                    self.assertNotEqual(j,a)
                    for x in (u,v):
                        self.assertEqual(x.bit_count(),k)
                        self.assertEqual(x&((1<<a)|(1<<j)),0)
                        hit.update((x|(1<<a),x|(1<<j)))
                self.assertEqual(hit,blocks)
                # No calls to the construction of the paths. Use ordinary
                # graph distances on every small graph and sample m=7.
                cases = sorted(blocks)[::19 if m==7 else 1]
                for x in cases:
                    reachable = neighborhood(graph,x,5 if g==2 else 6)
                    for i in range(n):
                        if not x>>i&1:
                            continue
                        for j in range(n):
                            if x>>j&1 or (g==2 and a not in (i,j)):
                                continue
                            self.assertIn(x^(1<<i)^(1<<j),reachable)

    def test_shared_paths(self):
        for k in range(2,10):
            labels = list(range(2*k-1))
            b,path = panel.hubs(labels,k)
            self.assertEqual(len(path),k)
            for u in path:
                self.assertEqual((b^u).bit_count(),2*(k//2))
            for v in combinations(labels,k):
                x = mask(v)
                self.assertTrue(any((x^u).bit_count()==2*(k//2) for u in path))

    def test_array(self):
        for x in (family.example(100),{"rows":[[1,i,i*i] for i in range(5)]}):
            q = solve.solve(x)
            d,u = len(q["cycle"]),Fraction(*q["power"])
            for a in range(len(x["rows"])):
                for g in (2,3):
                    f,h,sq = verify(x,panel.search(x,a,g),20 if g==2 else 12)
                    self.assertLessEqual(f**d,u**2)
                    self.assertLessEqual(u**2,sq**d)

    def test_bounds_reject_bad_records(self):
        x = family.example(103)
        out = panel.search(x)
        for i in range(7):
            r = deepcopy(out)
            if i==0:
                r["anchor"] = False
            if i==1:
                r["test"][0] = r["anchor"]
            if i==2:
                r["ratio"][0] += 1
            if i==3:
                r["upper"] = [1,1]
            if i==4:
                r["squared_gains"][2] = [1,10**130]
            if i==5:
                r["test"][1] = r["test"][2]
            if i==6:
                r["squared_gains"][0] = [1.0,1]
            with self.assertRaises(ValueError):
                verify(x,r)

    def test_invalid_input(self):
        for m in (1,2,False):
            with self.assertRaises(ValueError):
                panel.retained(m,0)
        with self.assertRaises(ValueError):
            panel.retained(4,0,4)
        with self.assertRaises(ValueError):
            panel.search({"rows":[[1,i,i*i] for i in range(6)]})
        with self.assertRaises(ValueError):
            panel.search({"rows":[[1,2,3]]*5})

    def test_records(self):
        path = Path(__file__).resolve().parent.parent/"orbits/unit/random-5.json"
        x = json.loads(path.read_text())
        for g in (2,3):
            verify(x,panel.search(x,groups_count=g),20 if g==2 else 12)


if __name__=="__main__":
    unittest.main()
