"""Count static folds by storing one page as a weighted language at each ideal."""
from collections import defaultdict

from page_shell import model


def extensions(pre):
    """Polynomial delay after acyclicity has been checked."""
    stack = [(set(pre), ())]
    while stack:
        left, word = stack.pop()
        if not left:
            yield word
        for x in left:
            if left.isdisjoint(pre[x]):
                stack.append((left - {x}, word + (x,)))


def controls(ideal, rows, pages):
    # Words are top first. Pending e=(a,b) precedes f=(c,d) in the stack
    # if c must open before a or b must close before d.
    domains = []
    for page in pages:
        live = [(a,b) for a,b in page if ideal >> a & 1 and not ideal >> b & 1]
        pred = {a: {c for c,d in live if rows[a] >> c & 1 or rows[d] >> b & 1}
                for a,b in live}
        left = set(pred)
        while left:
            ready = {x for x in left if left.isdisjoint(pred[x])}
            if not ready:
                return None, []
            left -= ready
        domains.append(extensions(pred))
    # Do not enumerate an exponentially larger fourth domain.
    active = list(range(4))
    seen = [[] for _ in pages]
    while len(active) > 1:
        for p in active.copy():
            w = next(domains[p], None)
            if w is None:
                if not seen[p]:
                    return None, []
                active.remove(p)
                if len(active) == 1:
                    break
            else:
                seen[p].append(w)
    hidden, = active
    seen[hidden] = [None]
    return hidden, [set(words) for words in seen]


def step(x, op):
    if not op:
        return x
    if op > 0:
        return (op-1,) + x
    if x and x[0] == -op-1:
        return x[1:]
    return None


class Languages:
    """A root vector and a DAG of letters. Each weight keeps one witness."""
    def __init__(self):
        self.nodes = [None]  # empty stack

    @staticmethod
    def add(vec, node, count, order):
        if node in vec:
            k, order = vec[node]
            count += k
        vec[node] = count, order

    def cons(self, letter, vec):
        self.nodes.append((letter, vec))
        return len(self.nodes)-1

    def transfer(self, src, op, v, dst):
        if op > 0:
            self.add(dst, self.cons(op-1, src), 1, (v,))
        else:
            for node, (k, w) in src.items():
                if op == 0:
                    self.add(dst, node, k, w+(v,))
                elif node and self.nodes[node][0] == -op-1:
                    for tail, (m, u) in self.nodes[node][1].items():
                        self.add(dst, tail, k*m, u+w+(v,))

    def read(self, vec, word):
        for letter in word:
            out = {}
            for node, (k, w) in vec.items():
                if node and self.nodes[node][0] == letter:
                    for tail, (m, u) in self.nodes[node][1].items():
                        self.add(out, tail, k*m, u+w)
            vec = out
        return vec.get(0, (0, ()))

    def put(self, dst, word, count, order):
        node = 0
        for letter in reversed(word):
            node = self.cons(letter, {node: (1, ())})
        self.add(dst, node, count, order)


def count(n, bits, stats=None):
    """Return (number of bottom-to-top orders, one permutation or None)."""
    rows, pages = model(n, bits)
    if rows is None:
        return 0, None
    pred = [sum(1 << u for u,r in enumerate(rows) if r >> v & 1)
            for v in range(3*n)]
    ops = [[0]*4 for _ in rows]
    for p,page in enumerate(pages):
        for a,b in page:
            ops[a][p], ops[b][p] = a+1, -a-1
    lang = Languages()

    def states(i):
        p, keys = controls(i, rows, pages)
        return p, keys, defaultdict(dict)

    layer = {0: states(0)}
    key = tuple(None if p == layer[0][0] else () for p in range(4))
    layer[0][2][key][0] = (1, ())
    for _ in rows:
        following = {}
        for i,(p,_,src) in layer.items():
            if not any(src.values()):
                continue
            for v,before in enumerate(pred):
                if i >> v & 1 or before & ~i:
                    continue
                j = i | (1 << v)
                if j not in following:
                    following[j] = states(j)
                q, allowed, dst = following[j]
                if not allowed:
                    continue
                op = ops[v]
                for s,vec in src.items():
                    if not vec:
                        continue
                    t = tuple(None if r == p else step(s[r],op[r]) for r in range(4))
                    if t.count(None) != 1:
                        continue
                    if p == q:
                        if all(t[r] in allowed[r] for r in range(4)):
                            lang.transfer(vec, op[p], v, dst[t])
                        continue
                    # Other endpoint specifies the missing old and new words.
                    if any(t[r] not in allowed[r] for r in range(4) if r not in (p,q)):
                        continue
                    for top in allowed[p]:
                        old = step(top, -op[p])
                        if old is not None:
                            k, order = lang.read(vec, old)
                            if k:
                                target = list(t)
                                target[p], target[q] = top, None
                                lang.put(dst[tuple(target)], t[q], k, order+(v,))
                                if stats is not None:
                                    stats[p,q] += 1
        layer = following
    if not layer:
        return 0, None
    _,_,final = layer[(1 << (3*n))-1]
    return next(iter(final.values()), {}).get(0, (0,None))
