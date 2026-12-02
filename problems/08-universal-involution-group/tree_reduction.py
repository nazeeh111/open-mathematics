"""Normalize commutators using equalities checked in the universal rank-three model."""

from functools import cache
from itertools import combinations
from hashlib import sha256

from tree_models import check_three_generator_rules


class Terms:
    def __init__(self, admissible_guards=False, class_six_guard=False):
        self.admissible_guards = admissible_guards or class_six_guard
        self.class_six_guard = class_six_guard
        self.weights = [0, 1, 1, 1, 1] if class_six_guard else None
        self.splits = [()] * 5  # 0 = identity, 1..4 = marked involutions
        self.known = {}
        check_three_generator_rules()

    @staticmethod
    def oriented(splits):
        for x, y in splits:
            yield x, y
            if x != y:
                yield y, x

    def bracket(self, x, y):
        key = tuple(sorted((x, y)))
        if key in self.known:
            return self.known[key]
        pending = [key]
        seen = set()
        value = None
        weight = self.weights[x] + self.weights[y] if self.class_six_guard else None
        while pending:
            pair = pending.pop()
            if pair in seen:
                continue
            seen.add(pair)
            if pair in self.known:
                value = self.known[pair]
                break
            a, b = pair
            if self.class_six_guard and a:
                assert self.weights[a] + self.weights[b] == weight
            if a == 0 or a == b or self.exceeds_class(a, b):
                value = 0
                break
            for p, q in ((a, b), (b, a)):
                for s, t in self.oriented(self.splits[p]):
                    if s == q or (self.commutes(s, q) and self.commutes(t, q)):
                        value = 0
                        break
                    # In an admissible group, two commuting inputs and a
                    # third involution generate a group of class at most three.
                    # The cyclic Hall-Witt identity then gives exact equality.
                    if self.admissible_guards and self.commutes(s, q):
                        rotated = self.bracket(q, t)
                        pending.append(tuple(sorted((rotated, s))))
                    # [[s,t],[s,v]] = [[[t,s],v],s].
                    for u, v in self.oriented(self.splits[q]):
                        if u == s:
                            nested = self.bracket(p, v)
                            pending.append(tuple(sorted((nested, s))))
                    # [[[q,v],t],q] = [[q,v],[q,t]].
                    for u, v in self.oriented(self.splits[s]):
                        if u == q:
                            other = self.bracket(q, t)
                            pending.append(tuple(sorted((s, other))))
                if value == 0:
                    break
            if value == 0:
                break
        if value is None:
            value = len(self.splits)
            self.splits.append(tuple(sorted(seen)))
            if self.class_six_guard:
                self.weights.append(weight)
        if self.class_six_guard and value:
            assert self.weights[value] == weight
        for pair in seen:
            self.known[pair] = value
        return value

    @cache
    def covers(self, node):
        result = {frozenset((node,)): 1}
        for left, right in self.splits[node]:
            for atoms, leaves in self.combine(left, right):
                result[atoms] = max(result.get(atoms, 0), leaves)
        return result

    def combine(self, left, right):
        for a, n in self.covers(left).items():
            for b, m in self.covers(right).items():
                atoms = a | b
                if len(atoms) <= (5 if self.admissible_guards else 3):
                    yield atoms, n + m

    @cache
    def guarded_bound(self, atoms, try_class_six=False):
        # Any split into two mutually commuting components kills a mixed tree.
        labels = sorted(atoms)
        size = len(labels)
        if size <= 2:
            return size
        missing = [(x,y) for x,y in combinations(labels,2) if not self.commutes(x,y)]
        component = {labels[0]}
        for _ in labels:
            for x,y in missing:
                if x in component or y in component:
                    component.update((x,y))
        if len(component) < size:
            return 0
        # A path (or a cycle of length at least five) has only paths
        # on connected supports of at most four distinct markings.
        degrees = {x: sum(x in edge for edge in missing) for x in labels}
        if max(degrees.values()) <= 2 and (len(missing) < size or size >= 5):
            return 3
        # All but one input generate an elementary abelian subgroup.
        if any(all(z in edge for edge in missing) for z in labels):
            return size
        if size == 4 and len(missing) <= 4:
            return 5  # Two commuting pairs, disjoint or sharing an input.
        if size == 4 and try_class_six:
            # A commuting pair and one vanishing cyclic triple bracket
            # make the marked triple class two. Omit the fourth atom so
            # the proof of this premise is a smaller bracket problem.
            noncommuting = set(missing)
            cover_weight = sum(self.weights[node] for node in labels)
            for u, v in combinations(labels, 2):
                if (u, v) in noncommuting:
                    continue
                for w in labels:
                    if w == u or w == v:
                        continue
                    assert self.weights[u] + self.weights[v] + self.weights[w] < cover_weight
                    if self.commutes(self.bracket(u, w), v):
                        return 6
        return 4 if size == 3 else float("inf")

    def exceeds_class(self, left, right):
        if not self.admissible_guards:
            return any(n > (0,1,2,4)[len(atoms)] for atoms,n in self.combine(left,right))
        for atoms, n in self.combine(left, right):
            try_class_six = self.class_six_guard and len(atoms) == 4 and n > 6
            if try_class_six:
                assert sum(self.weights[node] for node in atoms) <= (
                    self.weights[left] + self.weights[right]
                )
            if n > self.guarded_bound(atoms, try_class_six):
                return True
        return False

    @cache
    def commutes(self, x, y):
        """Use equality classes, centralizers, and a conditional rank-three implication."""
        pending = [(x, y)]
        seen = set()
        while pending:
            x, y = sorted(pending.pop())
            if (x, y) in seen:
                continue
            seen.add((x, y))
            value = self.bracket(x, y)
            if value == 0:
                return True
            for left, right in self.splits[value]:
                for u, v in ((left, right), (right, left)):
                    for s, t in self.oriented(self.splits[u]):
                        if self.commutes(s, v):
                            if self.commutes(t, v):
                                return True
                            # If s and v commute, [[s,t],v] vanishes
                            # precisely when [[v,t],s] vanishes.
                            pending.append((self.bracket(v, t), s))
        return False


def candidates(prefix, weight=14):
    if len(prefix) == weight:
        yield prefix
        return
    swap = (1, 2) if prefix.startswith("01203") else (0, 1)
    tail = prefix[5:] if prefix.startswith("01203") else prefix[4:]
    for c in "0123":
        if c == prefix[-1] or prefix[-3] == prefix[-1] and c == prefix[-2]:
            continue
        if c == str(swap[1]) and str(swap[0]) not in tail:
            continue
        yield from candidates(prefix + c, weight)


def main():
    terms = Terms()

    @cache
    def prefix_value(word):
        if len(word) == 1:
            return 1 + int(word)
        return terms.bracket(prefix_value(word[:-1]), 1 + int(word[-1]))

    words = sorted(w for initial in ("01203", "0123") for w in candidates(initial))
    assert len(words) == 17048

    def digest(rows):
        return sha256("".join(w + "\n" for w in rows).encode("ascii")).hexdigest()

    assert (
        digest(words)
        == "11872d74db02295a00d077720e1eed37b609e733463084f303001671bbb82615"
    )
    values = {w: prefix_value(w) for w in words}
    print("zero:", sum(v == 0 for v in values.values()))

    @cache
    def vanishes(w):
        if len(w) < 2:
            return False
        return vanishes(w[:-1]) or terms.commutes(prefix_value(w[:-1]), 1 + int(w[-1]))

    print("guarded zero:", sum(vanishes(w) for w in words))
    survivors = [w for w in words if not vanishes(w)]
    print("remaining tests:", len(survivors))
    print("remaining list SHA-256:", digest(survivors))


if __name__ == "__main__":
    main()
