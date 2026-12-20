"""Check the printed tables and both JSON examples without importing the producer."""
from collections import Counter
from itertools import combinations, permutations, product
import json
from pathlib import Path
import re
import sys

if not __debug__:
    raise RuntimeError("Assertions must be enabled")
HERE = Path(__file__).resolve().parent
PAPER = HERE.parents[2] if HERE.parent.parent.name == "anc" else HERE.parent


def edge(x, y):
    assert x != y
    return (min(x,y),max(x,y))


def consecutive(seq, closed=True):
    assert len(set(seq)) == len(seq)
    if closed:
        assert len(seq) >= 3
    return [edge(u,v) for u,v in zip(seq,seq[1:] + seq[:int(closed)])]


def petersen(s):
    t = re.search(r"two-element sets\s*\\\[(.*?)\\\]", s, re.S).group(1)
    labels = [set(x) for x in re.findall(r"\d+",t)]
    assert len(labels)==10 and {tuple(sorted(x)) for x in labels} == set(combinations("12345",2))
    e = {ij for ij in combinations(range(10),2) if labels[ij[0]].isdisjoint(labels[ij[1]])}
    expected = {edge(i,i+5) for i in range(5)}
    expected |= set(consecutive(list(range(5)))) | set(consecutive([5,7,9,6,8]))
    assert e == expected and len(e)==15
    return e


def colour_table(s):
    e = petersen(s)
    tab = re.findall(r"([ABCD])&(\d+)&(\d+)",s)
    assert len(tab) == len(set(tab)) == 18
    cases = {"A": (None, [1,2,1,5,4]), "B": (None, [2,3,1,5,4]),
             "C": (1, [5,4,2,6]), "D": (2, [1,5,4,1,3,7])}
    expanded = {k:set() for k in cases}
    count = 0
    for name,ports,word in tab:
        q,ends = cases[name]
        t = s.split("port vertices in order")[1].split(r"\end{array}")[0]
        choice,labels = re.search(r"^"+name+r"&([^&]*)&(.*)$", t, re.M).groups()
        assert list(map(int,re.findall(r"\d",choice))) == (ends[:2] if q is None else [q])
        assert list(map(int,re.findall(r"\d",labels))) == ends
        keep = set(range(1,10)) - {q}
        internal = sorted(pair for pair in e if set(pair) <= keep and
                          not (q is None and pair == tuple(ends[:2])))
        assert len(ports)==len(ends) and len(internal)==len(word)
        for v in keep:
            cols = [c for target,c in zip(ends,ports) if target == v]
            cols += [c for link,c in zip(internal,word) if v in link]
            assert sorted(cols) == list("123"), (name,v,ports,word)
            count += 1
        for pi in permutations((1,2,3)):
            expanded[name].add(tuple(pi[int(x)-1] for x in ports))

    # Check that each required assignment really occurs up to permutation.
    cols = range(1,4)
    checks = Counter()
    for a,b in permutations(cols,2):
        c = a ^ b
        for x,y,z in product(cols,repeat=3):
            if x^y^z == c:
                assert (a,b,x,y,z) in expanded["B"]
                checks["B"] += 1
            if x == c and y == z:
                assert (a,b,x,y,z) in expanded["A"]
                checks["A"] += 1
            if x^y^z == c and x != c:
                for t in cols:
                    assert (c,t,t,x,y,z) in expanded["D"]
                    checks["D"] += 1
    for u,v in product(cols,repeat=2):
        assert (u,u,v,v) in expanded["C"]
        checks["C"] += 1
    print("Flow rows",len(tab),"vertex tests",count,"extensions",sorted(checks.items()))
    return e


def private(s):
    # Suppress the contacts, then subdivide three designated edges.
    edges = {(i,j) for i in range(s-4) for j in range(s-4,s)}
    if s==7:
        edges.update([(3,4),(5,6)])
        marks = [(0,3),(3,4),(5,6)]
    else:
        assert s==8
        marks = [(0,4),(1,5),(2,6)]
    for j,(a,b) in enumerate(marks):
        edges.remove((a,b))
        edges.update([(a,s+j),(b,s+j)])
    return edges


def read_templates(e, s):
    face = s.split("in vertex order")[1].split(r"\[")[1].split(r"\]")[0]
    cycles = [list(map(int,x)) for x in re.findall(r"\d{5}",face)]
    choice = list(map(int,re.search(r"\(([\d,]+)\)",face).group(1).split(",")))
    assert len(cycles)==6 and len(choice)==10
    links = Counter()
    turns = {v:{} for v in range(10)}
    for k,c in enumerate(cycles):
        links.update(consecutive(c))
        assert choice.count(k)%2==0
        for v in c:
            i = c.index(v)
            turns[v][k] = edge(c[i-1],c[(i+1)%len(c)])
    assert links==Counter({pair:2 for pair in e})
    neighbours = {i:{u for u in range(10) if u!=i and edge(i,u) in e} for i in range(10)}
    labels = {}
    for v in range(10):
        assert Counter(turns[v].values())==Counter(combinations(sorted(neighbours[v]),2))
        a,b = turns[v][choice[v]]
        c, = neighbours[v]-{a,b}
        labels[v] = {u:i for i,u in enumerate((a,b,c))}
    words = re.findall(r"^([78])&" + "&".join([r"\\mathtt\{([a-c\d]+)\}"]*4),s,re.M)
    assert [x[0] for x in words]==["7","8"]
    for t,*paths in words:
        n = int(t)
        obtained = []
        for j,word in enumerate(paths):
            seq = [int(c) if c.isdigit() else n+"abc".index(c) for c in word]
            if j<3:
                assert (word[0]+word[-1]) == ("ab","ac","bc")[j]
                assert all(v<n for v in seq[1:-1])
                assert (len(seq)-1)%2 == (j==0)
            else:
                assert max(seq)<n and len(seq)%2==0
            obtained += consecutive(seq,j==3)
        assert Counter(obtained)==Counter(private(n))
    print("Verified both path templates and 30 turns")
    return labels


def six_paths(adj, s, t):
    # Unit capacity on each arc of the symmetric orientation.
    residual = [{v:1 for v in neighbours} for neighbours in adj]
    for _ in range(6):
        pred = dict.fromkeys(s)
        todo = list(s)
        for v in todo:
            if v in t:
                break
            for u,w in residual[v].items():
                if w and u not in pred:
                    pred[u] = v
                    todo.append(u)
        else:
            raise ValueError(("cut below six",s,t))
        while v not in s:
            u = pred[v]
            residual[u][v] -= 1
            residual[v][u] += 1
            v = u


def graph(n,labels,e):
    links = {p:n-15+i for i,p in enumerate(sorted(e))}
    next_label = 0
    edges = set()
    for v,d in labels.items():
        k = 8 if n==86 and v==0 else 7
        loc = list(range(next_label,next_label+k)) + [None]*3
        next_label += k
        for w,t in d.items():
            loc[k+t] = links[edge(v,w)]
        for a,b in private(k):
            p = edge(loc[a],loc[b])
            assert p not in edges
            edges.add(p)
    assert next_label==n-15 and len(edges)==2*n
    return edges


def partition(w, n, e):
    assert w["order"] == n
    assert list(map(list,sorted(e)))==w["edges"]
    assert len(w["cycles"]) == 16
    used = Counter()
    for c in w["cycles"]:
        assert len(c)%2==0 and all(type(v) is int and 0<=v<n for v in c)
        used.update(consecutive(c))
    assert used==Counter(e)


def hypotheses(n,e):
    adj = [set() for _ in range(n)]
    for a,b in e:
        adj[a].add(b)
        adj[b].add(a)
    assert all(len(x)==4 for x in adj)
    assert all(adj[a].isdisjoint(adj[b]) for a,b in e)
    deletions = 0
    for k in range(3):
        for cut in combinations(range(n),k):
            rest = set(range(n))-set(cut)
            todo = [rest.pop()]
            for v in todo:
                add = rest.intersection(adj[v])
                rest -= add
                todo.extend(add)
            assert not rest
            deletions += 1
    tests = 0
    for s in sorted(e)[:5]:
        for t in sorted(e):
            if set(s).isdisjoint(t):
                six_paths(adj,s,t)
                tests += 1
    print(n,"vertices,",len(e),"edges, 16 simple even cycles,",deletions,
          "deletion tests,",tests,"six-unit flows")


def must_reject(name, f, *args):
    try:
        f(*args)
    except (AssertionError,ValueError):
        print("Rejected",name)
    else:
        raise RuntimeError("Accepted invalid test: "+name)


def main(folder):
    s = (PAPER/"fourflows.tex").read_text()
    e = colour_table(s)
    must_reject("changed Petersen colour",colour_table,s.replace("21332223131","11332223131",1))
    t = (PAPER/"examples.tex").read_text()
    labels = read_templates(e,t)
    must_reject("changed turn",read_templates,e,t.replace("a315c","a335c",1))
    for n in (85,86):
        w = json.loads((folder/f"petersen-{n}.json").read_bytes())
        expected = graph(n,labels,e)
        partition(w,n,expected)
        hypotheses(n,expected)
        w["cycles"][0][1] = w["cycles"][0][0]
        must_reject("repeated vertex",partition,w,n,expected)


if __name__ == "__main__":
    main(Path(sys.argv[1]) if len(sys.argv)>1 else HERE/"witness")
