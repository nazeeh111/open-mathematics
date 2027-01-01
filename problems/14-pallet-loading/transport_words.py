"""Shared concatenation trees and exact equality of their values.

The equality routine uses recompression. It uncrosses maximal blocks,
then compresses pairs from a cut of the current alphabet. The test has
no hashing, random choices or expansion proportional to the word length.
"""

from collections import Counter, defaultdict

from transport_copies import check


class Rope:
    """Zero denotes the empty word. Other handles refer to previous nodes."""

    def __init__(self):
        self.nodes = [(0, 0, None)]
        self.ids = {}
        self.length = [0]
        self.height = [0]

    def _set(self, node):
        if node not in self.ids:
            a, b, _ = node
            self.ids[node] = len(self.nodes)
            self.nodes.append(node)
            self.length.append(self.length[a] + self.length[b] if a else 1)
            self.height.append(1 + max(self.height[a], self.height[b]))
        return self.ids[node]

    def literal(self, value):
        check(value is not None)
        return self._set((0, 0, value))

    def join(self, left, right):
        if not left or not right:
            return left or right
        return self._set((left, right, None))

    def combine(self, values):
        vals = [v for v in values if v]
        while len(vals) > 1:
            rest = [self.join(vals[i - 1], vals[i]) for i in range(1, len(vals), 2)]
            if len(vals) % 2:
                rest.append(vals[-1])
            vals = rest
        return vals[0] if vals else 0

    def power(self, word, n):
        check(type(n) is int and n >= 0)
        out = 0
        while n:
            if n % 2:
                out = self.join(out, word)
            n //= 2
            if n:
                word = self.join(word, word)
        return out

    def slice(self, word, a, b):
        """Extract [a,b), retaining the shape on each side of each cut."""
        check(0 <= a <= b <= self.length[word])
        tasks = [(word, a, b)]
        out = []
        while tasks:
            job = tasks.pop()
            if job is None:
                second, first = out.pop(), out.pop()
                out.append(self.join(first, second))
                continue
            w, i, j = job
            if i == j:
                out.append(0)
            elif i == 0 and j == self.length[w]:
                out.append(w)
            else:
                x, y, _ = self.nodes[w]
                middle = self.length[x]
                if j <= middle:
                    tasks.append((x, i, j))
                elif i >= middle:
                    tasks.append((y, i - middle, j - middle))
                else:
                    tasks.extend((None, (y, 0, j - middle), (x, i, middle)))
        check(len(out) == 1)
        return out[0]

    def letter(self, word, k):
        check(0 <= k < self.length[word])
        while self.length[word] > 1:
            x, y, _ = self.nodes[word]
            if k < self.length[x]:
                word = x
            else:
                k -= self.length[x]
                word = y
        return self.nodes[word][2]

    def ancestors(self, roots):
        reached = set()
        todo = list(roots)
        while todo:
            i = todo.pop()
            if i and i not in reached:
                reached.add(i)
                todo.extend(self.nodes[i][:2])
        return sorted(reached)

    def same(self, a, b):
        """Decide equality as ordinary strings over the literal alphabet."""
        if a == b:
            return True
        if self.length[a] != self.length[b]:
            return False
        if self.letter(a, 0) != self.letter(b, 0):
            return False
        if self.letter(a, self.length[a] - 1) != self.letter(b, self.length[b] - 1):
            return False
        return _recompress(self, a, b)


def _partition(gram, roots):
    """Conditional expectation for the directed cut on adjacent symbols."""
    first, last = {}, {}
    for x, rule in gram.items():
        a, b = rule[0], rule[-1]
        first[x] = first.get(a, a)
        last[x] = last.get(b, b)
    if all(len(gram[r]) == 1 and gram[r][0] < 0 for r in roots):
        return None
    weights = defaultdict(Counter)
    visits = Counter(roots)
    for x in reversed(gram):
        prev = None
        for y in gram[x]:
            if y > 0:
                visits[y] += visits[x]
            if prev is not None and visits[x]:
                nxt = first.get(y, y)
                check(prev != nxt)
                weights[prev][nxt] += visits[x]
                weights[nxt][prev] += 0
            prev = last.get(y, y)
    check(weights)
    left = {}
    for x, row in weights.items():
        score = 0
        for y, v in row.items():
            incoming = weights[y][x]
            if y not in left:
                score += v - incoming
            else:
                score += 2 * (-incoming if left[y] else v)
        left[x] = score >= 0
    return left


def _recompress(rope, a, b):
    # Positive IDs are variables and negative IDs are terminal symbols.
    gram = {
        i: (list(rope.nodes[i][:2]) if rope.nodes[i][0] else [-i])
        for i in rope.ancestors((a, b))
    }
    top = len(rope.nodes)
    roots = (top, top + 1)
    gram[top], gram[top + 1] = [a], [b]
    fresh = -top
    while True:
        for block in (True, False):
            left = None if block else _partition(gram, roots)
            if not block and left is None:
                return gram[top][0] == gram[top + 1][0]
            names = {}

            def token(pair, names=names):
                nonlocal fresh
                if pair not in names:
                    names[pair] = fresh
                    fresh -= 1
                return names[pair]

            replacements = {}
            updated = {}
            for x, rule in gram.items():
                seq = []
                for y in rule:
                    if y > 0:
                        values = replacements[y]
                    else:
                        values = ((y, 1),) if block else (y,)
                    for v in values:
                        if (
                            block
                            and isinstance(v, tuple)
                            and seq
                            and isinstance(seq[-1], tuple)
                            and seq[-1][0] == v[0]
                        ):
                            v = v[0], seq.pop()[1] + v[1]
                        seq.append(v)
                check(seq)
                if x not in roots:
                    prefix, suffix = [], []
                    if block:
                        check(isinstance(seq[0], tuple) and isinstance(seq[-1], tuple))
                        prefix.append(seq.pop(0))
                        if seq:
                            suffix.append(seq.pop())
                    else:
                        if seq[0] < 0 and not left.get(seq[0], False):
                            prefix.append(seq.pop(0))
                        if seq and seq[-1] < 0 and left.get(seq[-1], False):
                            suffix.append(seq.pop())
                    replacements[x] = prefix + ([x] if seq else []) + suffix
                if not seq:
                    continue
                result = []
                for v in seq:
                    if block:
                        if isinstance(v, tuple):
                            result.append(v[0] if v[1] == 1 else token(v))
                        else:
                            result.append(v)
                    elif (
                        v < 0
                        and not left.get(v, False)
                        and result
                        and result[-1] < 0
                        and left.get(result[-1], False)
                    ):
                        result.append(token((result.pop(), v)))
                    else:
                        result.append(v)
                updated[x] = result
            gram = updated


class Group:
    """Reduced syllable words in C_d * C_d. Axis 0 is horizontal."""

    def __init__(self, d):
        check(type(d) is int and d >= 2)
        self.d = d
        self.rope = Rope()
        self.flipped = {0: 0}
        self.normal = {0: 0}

    def step(self, axis, power):
        check(axis in (0, 1) and type(power) is int)
        return self.rope.literal((axis, power % self.d)) if power % self.d else 0

    def inverse(self, w):
        if w not in self.flipped:
            todo = [w]
            while todo:
                v = todo.pop()
                if v in self.flipped:
                    continue
                a, b, value = self.rope.nodes[v]
                if not a:
                    axis, power = value
                    z = self.step(axis, -power)
                elif a in self.flipped and b in self.flipped:
                    z = self.rope.join(self.flipped[b], self.flipped[a])
                else:
                    todo.extend((v, a, b))
                    continue
                self.flipped[v] = z
                self.flipped[z] = v
        return self.flipped[w]

    def _product(self, a, b):
        if not a or not b:
            return a or b
        r = self.rope
        n, m = r.length[a], r.length[b]
        l = min(n, m)
        if r.letter(a, n - 1)[0] != r.letter(b, 0)[0]:
            return r.join(a, b)
        k = 0
        if r.letter(a, n - 1) == r.letter(self.inverse(b), m - 1):
            if r.same(self.inverse(r.slice(a, n - l, n)), r.slice(b, 0, l)):
                return r.join(r.slice(a, 0, n - l), r.slice(b, l, m))
            lo, hi = 1, l + 1
            while lo + 1 < hi:
                mid = (lo + hi) // 2
                if r.same(self.inverse(r.slice(a, n - mid, n)), r.slice(b, 0, mid)):
                    lo = mid
                else:
                    hi = mid
            k = lo
        if k == l:
            return r.join(r.slice(a, 0, n - k), r.slice(b, k, m))
        x, u = r.letter(a, n - k - 1)
        y, v = r.letter(b, k)
        if x != y:
            return r.join(r.slice(a, 0, n - k), r.slice(b, k, m))
        check((u + v) % self.d)
        return r.combine(
            (r.slice(a, 0, n - k - 1), self.step(x, u + v), r.slice(b, k + 1, m))
        )

    def reduce(self, w):
        r = self.rope
        for x in r.ancestors([w]):
            if x not in self.normal:
                a, b, _ = r.nodes[x]
                self.normal[x] = (
                    x if not a else self._product(self.normal[a], self.normal[b])
                )
        return self.normal[w]

    def equal(self, a, b):
        return self.rope.same(self.reduce(a), self.reduce(b))
