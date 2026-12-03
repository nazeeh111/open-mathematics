"""Independent local replay of the exported hypercentral proof slice.

Does not import the discovery program or its implication graph. Ordinary
normalization is delegated to tree_reduction.Terms; each hypercentral rule
is reconstructed from its mathematical local witness. This is a computational
check, not a replacement for the separate audit of that normalizer/local bounds.
"""
import argparse
import json
from functools import cache
from itertools import combinations, permutations
from collections import Counter
from tree_reduction import Terms
from first_residual_module import Group


def verify(path):
    rows = json.loads(path.read_text())
    t = Terms(admissible_guards=True)

    def parse(s):
        def read(i):
            if s[i] == 'e': return 0, i + 1
            if s[i].isdigit(): return int(s[i]) + 1, i + 1
            assert s[i] == '('
            a, i = read(i + 1)
            b, i = read(i)
            assert s[i] == ')'
            return t.bracket(a, b), i + 1
        n, end = read(0)
        assert end == len(s)
        return n

    node = {old: parse(expr) for old, expr, _, _ in rows}
    assert len(node) == len(rows)
    # Audit B2 independently of the exported proof and its known-seed list.
    # The actual B2 spelling is 0120320; the class-two template identifies
    # the seed spelling 0123020 with it.
    leaf_terms = Terms(admissible_guards=True, class_six_guard=True)
    leaf = 1
    for digit in '120320':
        leaf = leaf_terms.bracket(leaf, int(digit) + 1)
    @cache
    def upper_leaf(n, height):
        if not n: return True
        if not height: return False
        return all(upper_leaf(leaf_terms.bracket(n, j), height - 1)
                   for j in range(1, 5))
    assert upper_leaf(leaf, 4), 'Independent ordinary Z4 certificate for B2 failed'
    print('B2 independently certified in Z4 from ordinary class guards.')
    model = Group()
    mul = model.multiply
    def comm(a, b): return mul(mul(a, b), mul(a, b))
    pairs = tuple(combinations(range(3), 2))
    pair_values = [comm(i + 1, j + 1) for i, j in pairs]

    @cache
    def normal(mask):
        conjugates = {pair_values[i] for i in range(3) if mask >> i & 1}
        queue = list(conjugates)
        for x in queue:
            for mark in (1, 2, 3):
                y = mul(mul(mark, x), mark)
                if y not in conjugates:
                    conjugates.add(y); queue.append(y)
        result = {0}; queue = [0]
        for x in queue:
            for y in conjugates:
                z = mul(x, y)
                if z not in result:
                    result.add(z); queue.append(z)
        return result

    @cache
    def covers(n):
        out = {(frozenset((n,)), (n,), 1)}
        for a, b in tuple(t.splits[n]):
            for aa, ca, la in covers(a):
                for ab, cb, lb in covers(b):
                    if len(aa | ab) <= 3 and la + lb <= 4:
                        out.add((aa | ab, ca + cb + (0,), la + lb))
        return out

    @cache
    def chains(n, length):
        if length == 1: return {(n,)}
        return {prefix + (b,) for a, b in t.oriented(tuple(t.splits[n]))
                for prefix in chains(a, length - 1)}

    def applies(y, a, c):
        return (t.commutes(y, c) and t.commutes(t.bracket(y, a), c)
                and t.commutes(t.bracket(a, c), y))

    def value(word):
        x = word[0]
        for y in word[1:]: x = t.bracket(x, y)
        return x

    perms = tuple(permutations(range(1, 5)))
    b2 = {value(tuple(p[int(c)] for c in '0123020')) for p in perms}
    local_zeros = {value(tuple(p[int(c)] for c in '01230320')) for p in perms}

    def template_zero(n):
        if n in local_zeros: return True
        for y, d, a, d2, c, a2 in chains(n, 6):
            if d == d2 and a == a2 and applies(y, a, c): return True
        for y, d, a, c, d2, a2 in chains(n, 6):
            if d == d2 and a == a2 and applies(y, a, c): return True
        return False

    def template_equal(a, b):
        for source, target in ((a,b),(b,a)):
            for y, d, z, c, z2 in chains(source, 5):
                if z == z2 and applies(y,z,c) and value((y,z,d,c,z)) == target:
                    return True
        return False

    def rename(n, perm):
        if n <= 4: return 0 if not n else perm[n-1]
        a,b = t.splits[n][0]
        return t.bracket(rename(a,perm),rename(b,perm))

    def rank_three(n, left):
        for atoms, code, _ in covers(n):
            if len(atoms) != 3: continue
            assignment = sorted(atoms)
            mask = sum(1 << k for k,(i,j) in enumerate(pairs)
                       if t.bracket(assignment[i],assignment[j]) in left)
            stack = []
            for token in code:
                if token: stack.append(assignment.index(token) + 1)
                else:
                    b,a=stack.pop(),stack.pop(); stack.append(comm(a,b))
            assert len(stack)==1
            if stack[0] in normal(mask): return True
        return False

    def hall(n, left):
        for base in left | {n}:
            for a,b in tuple(t.splits[base]):
                for child,other in ((a,b),(b,a)):
                    for x,y in tuple(t.splits[child]):
                        cycle=(base,t.bracket(t.bracket(y,other),x),
                               t.bracket(t.bracket(other,x),y))
                        for i,j in combinations(range(3),2):
                            if cycle[3-i-j] == n and {cycle[i],cycle[j]} <= left:
                                return True
        return False

    known = set(); counts=Counter()
    for old, expression, tag, prerequisites in rows:
        assert set(prerequisites) <= known, (old, 'forward reference')
        n=node[old]; left={node[i] for i in prerequisites}
        ok = n == 0
        if not ok:
            if tag == 'B2': ok=n in b2
            elif tag == 'class-two-zero': ok=template_zero(n)
            elif tag == 'ordinary-zero': ok=any(t.commutes(a,b) for a,b in tuple(t.splits[n]))
            elif tag == 'child': ok=any(a in left or b in left for a,b in tuple(t.splits[n]))
            elif tag == 'center': ok={t.bracket(n,i) for i in range(1,5)} <= left
            elif tag == 'symmetry': ok=any(rename(a,p)==n for a in left for p in perms)
            elif tag == 'class-two-equality': ok=any(template_equal(a,n) for a in left)
            elif tag == 'rank-three': ok=rank_three(n,left)
            elif tag == 'Hall-Witt': ok=hall(n,left)
        assert ok, (old,expression,tag,prerequisites,'no independent witness')
        known.add(old);counts[tag]+=1
    targets={value((1,2,4,1)),value((1,2,3,1,4))}
    assert targets <= {node[i] for i in known}
    print('Independently reconstructed proof rows:',len(rows),dict(sorted(counts.items())))
    print('Both rank-three-center targets certified modulo the hypercenter.')


def verify_parity_coverage():
    """Direct elementwise orbit coverage; no dihedral closure rules."""
    from collections import deque
    h = Group()
    size = len(h.words)
    parity = [sum(1 << j for j in range(3) if w.count(j) % 2) for w in h.words]
    marks = [r[0] for r in h.right_marks]
    parent = {w: i for i, w in enumerate(h.words)}
    parents = [(parent[w[:-1]], w[-1]) for w in h.words[1:]]
    substitutions = []
    for j in range(3):
        for x in h.involutions:
            if parity[x] == 1 << j and x != marks[j]:
                images = marks.copy(); images[j] = x; substitutions.append(images)
    substitutions.extend(([marks[1],marks[0],marks[2]], [marks[0],marks[2],marks[1]]))
    actions = []
    for images in substitutions:
        action = [0]
        for p,j in parents: action.append(h.multiply(action[p], images[j]))
        assert len(set(action)) == size
        # Verify homomorphism on all right-generator edges, independently
        # of the universal-property argument for a square-one substitution.
        for x in range(size):
            for j in range(3):
                assert action[h.right_marks[j][x]] == h.multiply(action[x],images[j])
        actions.append(action)
    inverse = []
    for x,w in enumerate(h.words):
        y=0
        for j in reversed(w): y=h.right_marks[j][y]
        assert h.multiply(x,y)==h.multiply(y,x)==0
        inverse.append(y)
    actions.append(inverse)
    def spell(word):
        x=0
        for j in word: x=h.right_marks['bcd'.index(j)][x]
        return x
    known={0} | set(h.involutions) | {spell(w) for w in ('bc','bcbcd','bcbcdbd')}
    queue=deque(known)
    while queue:
        x=queue.popleft()
        for action in actions:
            y=action[x]
            if y not in known: known.add(y);queue.append(y)
    remaining=Counter(parity[x] for x in range(size) if x not in known)
    assert dict(remaining)=={0:128,7:256},remaining
    assert all(x in known for x in range(size) if parity[x] not in (0,7))
    print('Direct parity coverage checked; remaining:',dict(sorted(remaining.items())))


if __name__=='__main__':
    from pathlib import Path
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('certificate',type=Path)
    p.add_argument('--parity',action='store_true',help='also verify the direct finite-complement coverage')
    args=p.parse_args()
    verify(args.certificate)
    if args.parity: verify_parity_coverage()
