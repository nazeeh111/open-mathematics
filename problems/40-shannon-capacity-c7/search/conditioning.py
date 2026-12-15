"""Optimize versions of subexpressions with the other terminal positions fixed.

A proposed placement is never accepted on the strength of a cut alone.
This program reassembles it. The two certificate checkers do not import it.
"""
import argparse
from collections import Counter, defaultdict
from functools import cache
from hashlib import sha256
from itertools import combinations
from math import prod
from pathlib import Path
import json

from refine import read, check, side, expand
from terminal import levels
from mix import independent
from verify import Grammar, root_floor
from replay import compress


def order_of(g):
    return [p[:-1]+g.layout['tail_triples'][z] for p in g.layout['parents']
            for z in g.layout['templates'][p[-1]]]


def neighbors(g, slot):
    tests = []
    for j, col in enumerate(zip(*g.final, strict=True)):
        if j == slot:
            continue
        pos = defaultdict(int)
        for i, x in enumerate(col):
            pos[x] |= 1 << i
        tests.append((j, {x: sum(m for y, m in pos.items() if not g.apart(x, y))
                          for x in pos}))
    result = []
    for i, r in enumerate(g.final):
        hits = -1
        for j, tab in tests:
            hits &= tab[r[j]]
        check(hits >> i & 1, 'diagonal')
        hits ^= 1 << i
        nb = []
        while hits:
            lsb = hits & -hits
            nb.append(lsb.bit_length() - 1)
            hits ^= lsb
        result.append(nb)
    return result


def quotient(tags, graph, mult, rounds):
    colors = tags
    n = 0
    for step in range(rounds + 1):
        keys = {}
        labels = []
        for i, tag in enumerate(tags):
            sig = tuple(sorted({colors[j] for j in graph[i]})) if step else ()
            labels.append(keys.setdefault((tag, sig), len(keys)))
        colors = labels
        if len(keys) == n:
            break
        n = len(keys)
    near = [set() for _ in keys]
    total = [0] * n
    for i, color in enumerate(colors):
        near[color].update(colors[j] for j in graph[i])
        total[color] += mult[i]
    check(all(i not in s for i, s in enumerate(near)), 'loop')
    return [k for k, _ in keys], near, total, colors


class Sites:
    """Keep distinct occurrences of the same side leaf in a given token."""
    def __init__(self, g):
        self.g = g
        self.labels = {}
        self.sites = defaultdict(list)
        self.children = {}
        self.values = {}
        self.range = {}
        self.weights = {}
        self.old = {}
        self.address = {}
        self.sign = {}

    @cache
    def active(self, x):
        if x in self.g.leaves:
            return self.g.leaves[x][0] != 'base'
        return any(self.active(y) for r in self.g.rows[x] for y in r)

    def build(self, tag, orig, state, path=(), pos=0, mult=1):
        g = self.g
        key = len(self.values)
        self.values[key] = state
        if not self.active(orig):
            check(orig == state, 'inactive subtree differs')
            self.children[key] = ()
            self.range[key] = ()
        elif orig in g.leaves:
            kind, name = g.leaves[orig]
            k = int(name)
            options = levels(g.sides, k)
            out = kind == 'outside'
            v = next(i for i, t in enumerate(options) if t[0 if out else 1] == g.weights[state])
            self.old[key] = v
            self.sign[key] = out
            self.weights[key] = mult
            self.address[key] = path
            self.sites[pos, k].append((tag, key))
            self.children[key] = ()
            self.range[key] = (key,)
        else:
            branches = []
            for i, (before, now) in enumerate(zip(g.rows[orig], g.rows[state], strict=True)):
                mass = prod(g.weights[y] for y in now)
                children = []
                start = pos
                for j, (a, b) in enumerate(zip(before, now, strict=True)):
                    children.append(self.build(tag, a, b, path+(i, j), start, mult*(mass//g.weights[b])))
                    start += g.widths[b]
                branches.append(children)
            self.children[key] = branches
            self.range[key] = tuple(z for row in branches for t in row for z in self.range[t])
        return key

    @cache
    def fixed(self, state):
        key = len(self.values)
        self.values[key] = state
        self.range[key] = ()
        self.children[key] = ([] if state in self.g.leaves else
                              [[self.fixed(x) for x in r] for r in self.g.rows[state]])
        return key

    @cache
    def must(self, i, j):
        """One sufficient system of implications for the current witnesses.

        An arc u -> v means level(u) <= level(v). An arc to or from -1
        freezes a site. Sides whose current separation is independent of
        these levels impose no condition. For two products choose the
        least expensive current witness by the number of required arcs.
        """
        g = self.g
        a, b = self.values[i], self.values[j]
        if i != j:
            check(g.apart(a, b), 'requested a missing witness')
        if not self.range[i] and not self.range[j]:
            return frozenset()
        if not self.range[i] and a not in g.leaves and not self.children[i]:
            return self.must(self.fixed(a), j)
        if not self.range[j] and b not in g.leaves and not self.children[j]:
            return self.must(i, self.fixed(b))
        if not self.children[i] or not self.children[j]:
            if i in self.old and j in self.old and self.sign[i] != self.sign[j]:
                u, v = (i, j) if self.sign[i] else (j, i)
                if self.old[u] <= self.old[v]:
                    return frozenset([(u, v)])
            if ((self.sign.get(i) and b in g.neutral and not self.range[j]) or
                    (self.sign.get(j) and a in g.neutral and not self.range[i])):
                return frozenset()
            return frozenset((t, -1) for t in self.range[i]+self.range[j])
        edges = set()
        for u, l in enumerate(self.children[i]):
            for v, r in enumerate(self.children[j]):
                if i == j and u >= v:
                    continue
                options = []
                for x, y in zip(l, r, strict=True):
                    if g.apart(self.values[x], self.values[y]):
                        option = self.must(x, y)
                        options.append(option)
                        if not option:
                            break
                check(options, 'no witness')
                edges.update(min(options, key=len))
        return frozenset(edges)

    def internal(self, root):
        es = set()
        def collect(i):
            if not self.children[i]:
                return
            es.update(self.must(i, i))
            for row in self.children[i]:
                for j in row:
                    collect(j)
        collect(root)
        return es


def solve(g, tags, graph, mult, *, focus=None, width=None):
    sites = Sites(g)
    ids = list(dict.fromkeys(tags))
    roots = {t: sites.build(t, *t) for t in ids}
    used = defaultdict(list)
    for c, key in enumerate(tags):
        used[key].append(c)
    internal = {t: sites.internal(roots[t]) for t in ids}
    arcs = defaultdict(list)
    fix = set()
    def record(t, u, pairs):
        for i, j in sorted(pairs):
            if j == -1:
                fix.add(i)
            else:
                arcs[i].append((j, u if i in sites.range[roots[t]] else t))
    for t, es in internal.items():
        record(t, t, es)
    compare = {(tags[c], tags[d]) for c, nb in enumerate(graph) for d in nb if tags[c] < tags[d]}
    for t, u in sorted(compare):
        record(t, u, sites.must(roots[t], roots[u]))

    chosen = [[] for _ in tags]
    stats = Counter()
    for (pos,k), entries in sorted(sites.sites.items()):
        opts = levels(g.sides, k)
        if (focus is not None and pos != focus) or (width is not None and k!=width):
            for t, p in entries:
                v = sites.old[p]
                if v:
                    for c in used[t]:
                        chosen[c].append((sites.address[p], opts[v][2]))
            continue
        left, right, index = [], [], {}
        for t, p in entries:
            group = left if sites.sign[p] else right
            for c in used[t]:
                index[p, c] = len(group)
                group.append((p, c, sites.weights[p] * mult[c]))
        links = []
        for p, c, _ in left:
            nb = []
            for q, target in arcs[p]:
                if target == tags[c]:
                    nb.append(index[q, c])
                else:
                    nb.extend(index[q, d] for d in graph[c] if tags[d] == target)
            links.append(nb)
        prior = None
        change = {}
        stats['sites'] += len(left)+len(right)
        stats['edges'] += sum(map(len,links))
        for z, ((x,y,_), (a,b,label)) in enumerate(zip(opts, opts[1:]), 1):
            check(a > x and b < y, 'orientation')
            gains = [(a-x)*w for p,c,w in left]
            costs = [(y-b)*w for p,c,w in right]
            # A forced outside level cannot increase. A forced inside
            # level cannot decrease. The opposite bounds are automatic
            # at an optimum when the starting choice is feasible.
            inf = sum(gains)+sum(costs)+1
            for i,(p,c,_) in enumerate(left):
                if p in fix:
                    gains[i] = inf if sites.old[p] >= z else 0
            for i,(p,c,_) in enumerate(right):
                if p in fix:
                    costs[i] = 0 if sites.old[p] >= z else inf
            take, stay = independent(links, gains, costs)
            now = (set(take), set(range(len(right))) - set(stay))
            for vertices, indices in zip((left,right), now, strict=True):
                for i,(p,c,_) in enumerate(vertices):
                    if p in fix:
                        if sites.old[p] >= z:
                            indices.add(i)
                        else:
                            indices.discard(i)
            check(all(j in now[1] for i in now[0] for j in links[i]), 'missing implication')
            if prior:
                check(now[0]<=prior[0] and now[1]<=prior[1], 'non-nested cuts')
            prior = now
            for vertices, subset in zip((left,right), now, strict=True):
                for i in subset:
                    p, c, _ = vertices[i]
                    change[p, c] = label
        for (p, c), name in change.items():
            chosen[c].append((sites.address[p], name))
    sites.must.cache_clear()
    sites.active.cache_clear()
    sites.fixed.cache_clear()
    print('model',len(tags),dict(stats),'frozen',len(fix),flush=True)
    return [sorted(sc) for sc in chosen]


def optimize(g, order, slot, depth, *, focus=None, graph=None, width=None):
    raw = g.ports()
    original = [r[slot] for r in order]
    tags = [(raw[t], row[slot]) for t, row in zip(original, g.final, strict=True)]
    weights = [prod(g.weights[x] for j, x in enumerate(r) if slot != j) for r in g.final]
    if depth == -1:
        # Conservatively preserve every current separation between these
        # labels, even if a second column could also carry the comparison.
        kinds = list(dict.fromkeys(tags))
        inv = {p:i for i,p in enumerate(kinds)}
        cls = [inv[p] for p in tags]
        edges = [{i for i,(_,x) in enumerate(kinds) if g.apart(x,t)} for _,t in kinds]
        value = [0]*len(kinds)
        for i,w in zip(cls,weights,strict=True):
            value[i] += w
    else:
        if graph is None:
            graph = neighbors(g, slot)
        kinds, edges, value, cls = quotient(tags, graph, weights, depth)
    changes = solve(g, kinds, edges, value, focus=focus, width=width)
    versions = [g.substitute(t, changes[i]) for i,(t,_) in enumerate(kinds)]
    check(all(g.apart(versions[a], versions[b]) for a, ns in enumerate(edges)
              for b in ns if a < b), 'failed revised comparison')
    new = {}
    for r, (token, i) in enumerate(zip(original, cls, strict=True)):
        y = versions[i]
        if y != g.tokens[token]:
            new.setdefault((token, y), [token,slot,changes[i],[]])[3].append(r)
    score = sum(w*g.weights[y] for w,y in zip(value,versions,strict=True))
    return list(new.values()), score


def current(sides,d,copies):
    return Grammar(sides,d['switches'],d['variants'],d['links'],copies)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('input',type=Path)
    parser.add_argument('cache',type=Path)
    parser.add_argument('output',type=Path)
    parser.add_argument('steps',nargs='+',help='column,depth[,offset]')
    parser.add_argument('--profile',type=Path,help='use previously calculated side counts for proposals')
    args=parser.parse_args()
    args.cache.mkdir(exist_ok=True,parents=True)
    root = Path(__file__).resolve().parent
    sig = sha256()
    for src in ('conditioning.py','terminal.py','mix.py','refine.py','../verify.py',
                '../data/rules.json','../data/rectangles.json.gz'):
        sig.update((root/src).read_bytes())
    sig.update(args.input.read_bytes())
    d = read(args.input)
    if args.profile:
        sides=read(args.profile)['side_counts']
    else:
        sides={'2':[134753,27512], **{n:list(side(v)) for n,v in expand(d).items()}}
    sig.update(json.dumps(sides,sort_keys=True).encode())
    old = d['copies']
    g=current(sides,d,old)
    check(g.mass==int(d['M']), 'input count')
    order=order_of(g)
    for stage in args.steps:
        step = list(map(int,stage.split(',')))
        slot, depth = step[:2]
        focus = step[2] if len(step)>2 else None
        print('optimize',stage,flush=True)
        h = sha256(sig.digest()+json.dumps([old,step],separators=(',',':')).encode())
        path = args.cache/(h.hexdigest()+'.json.gz')
        if not path.exists():
            cols,score=optimize(g,order,slot,depth,focus=focus)
            updated=[row for row in old if row[1]!=slot]+cols if score>g.mass else old
            test=current(sides,d,updated)
            check(test.mass==max(score,g.mass),'objective mismatch')
            compress(path,dict(copies=updated,M=str(test.mass)))
        candidate = read(path)
        old=candidate['copies']
        g=current(sides,d,old)
        check(g.mass==int(candidate['M']), 'cache mismatch')
        d.update(copies=old,M=str(g.mass),lower=root_floor(g.mass))
        compress(args.output,d)
        print('step',stage,d['lower'],len(old),sum(len(t[3]) for t in old),flush=True)


if __name__=='__main__':
    main()
