"""Verify weak layer orders and find certificates with a bounded number of groups.

Four Motzkin words encode the four matching pages on ordered groups.  Searching
up to k groups takes O(poly(n,k) * 81**k) time and O(n+k) Python entries.
The returned certificate is checked independently, including its rounded stack.
"""
import argparse
from itertools import product


def hinges(n):
    for row in range(3):
        for col in range(n):
            a = row*n + col
            if col+1 < n:
                yield a, a+1, col % 2
            if row < 2:
                yield a, a+n, 2+row


def directions(n, labels):
    if n < 1 or len(labels) != 5*n-3 or any(c not in '01' for c in labels):
        raise ValueError('expected positive width and 5n-3 binary hinge labels')
    return [(b,a,p) if int(bit) ^ ((a//n+a%n) % 2) else (a,b,p)
            for (a,b,p), bit in zip(hinges(n), labels)]


def labels_from_groups(n, groups):
    if len(groups) != 3*n:
        raise ValueError('expected one group per cell')
    if any(groups[a] == groups[b] for a,b,_ in hinges(n)):
        raise ValueError('neighboring cells cannot be tied')
    return ''.join(str(int(groups[a] > groups[b]) ^ ((a//n+a%n) % 2))
                   for a,b,_ in hinges(n))


def locally_valid(n, labels):
    edges = {(a,b):int(x) for (a,b,_),x in zip(hinges(n), labels)}
    for row in range(2):
        for col in range(n-1):
            a = row*n+col
            if (edges[a,a+1] + edges[a,a+n] + edges[a+1,a+1+n]
                    + edges[a+n,a+n+1]) % 2 != 1:
                return False
    return True


def rounded_order(n, groups):
    """Even checkerboard cells first; opposite lexicographic tie orders."""
    return tuple(sorted(range(3*n), key=lambda v:
                        (groups[v], (v//n+v%n) % 2,
                         -v if (v//n+v%n) % 2 else v)))


def valid_stack(n, labels, order):
    arcs = directions(n, labels)
    if sorted(order) != list(range(3*n)):
        return False
    incident = [[] for _ in order]
    for a,b,p in arcs:
        incident[a].append((b,p,True))
        incident[b].append((a,p,False))
    stacks = [[] for _ in range(4)]
    for v in order:
        for other,page,opens in incident[v]:
            if opens:
                stacks[page].append(other)
            elif not stacks[page] or stacks[page].pop() != v:
                return False
    return not any(stacks)


def preorder_constraints(n, labels, groups):
    """Check directions, Maekawa, and all signed mixed differences.

    Group IDs are consecutive ordered integers, with every group occupied.
    """
    arcs = directions(n, labels)
    if (len(groups) != 3*n or any(type(g) is not int or g < 0 for g in groups)
            or sorted(set(groups)) != list(range(max(groups, default=-1)+1))):
        return False
    if not locally_valid(n, labels) or any(groups[a] >= groups[b] for a,b,_ in arcs):
        return False
    pages = [[] for _ in range(4)]
    for a,b,p in hinges(n):
        pages[p].append((a,b))
    def comparison(a,b):
        return int(groups[a] < groups[b]) - int(groups[a] > groups[b])
    for page in pages:
        for i,(a,b) in enumerate(page):
            for c,d in page[:i]:
                if (comparison(a,c)-comparison(b,c)
                        -comparison(a,d)+comparison(b,d)):
                    return False
    return True


def verify_preorder(n, labels, groups):
    """Verify the weak preorder and independently verify its rounded stack."""
    return (preorder_constraints(n, labels, groups)
            and valid_stack(n, labels, rounded_order(n, groups)))


def page_templates(k):
    """Every noncrossing partial matching once, by its Motzkin event word."""
    mates = [-1]*k
    opened = []
    def visit(i):
        if i == k:
            if not opened:
                yield tuple(mates)
            return
        # Absent, opening, or closing. An unmatched opening cannot survive.
        yield from visit(i+1)
        if len(opened)+1 <= k-i-1:
            opened.append(i)
            yield from visit(i+1)
            opened.pop()
        if opened:
            a = opened.pop()
            mates[a] = i
            mates[i] = a
            yield from visit(i+1)
            mates[a] = mates[i] = -1
            opened.append(a)
    yield from visit(0)


def template_tuples(k, prefix=()):
    if len(prefix) == 4:
        yield prefix
    else:
        for page in page_templates(k):
            yield from template_tuples(k, prefix+(page,))


def propagate(n, arcs, template, root, k):
    incident = [[] for _ in range(3*n)]
    for a,b,p in arcs:
        incident[a].append((b,p))
        incident[b].append((a,p))
    groups = [-1]*(3*n)
    groups[0] = root
    pending = [0]
    for a in pending:
        for b,p in incident[a]:
            target = template[p][groups[a]]
            if target < 0:
                return None
            if groups[b] < 0:
                groups[b] = target
                pending.append(b)
            elif groups[b] != target:
                return None
    if len(pending) != 3*n or len(set(groups)) != k:
        return None
    if any(groups[a] >= groups[b] for a,b,_ in arcs):
        return None
    return tuple(groups)


def find_preorder(n, labels, k):
    """Return a verified certificate using at most k ordered groups, or None.

    Connected physical hinges force every group after choosing cell 0's group.
    Unused template groups are excluded; smaller counts are searched separately.
    """
    arcs = directions(n, labels)
    if k < 1:
        raise ValueError('the group bound must be positive')
    if not locally_valid(n, labels):
        return None
    for count in range(1, min(k,3*n)+1):
        for template in template_tuples(count):
            for root in range(count):
                groups = propagate(n, arcs, template, root, count)
                if groups is not None and verify_preorder(n, labels, groups):
                    return groups
    return None


def six_group_example(n):
    if n < 2:
        raise ValueError('the six-group example needs width at least two')
    groups = tuple(row if col % 2 == 0 else 5-row
                   for row in range(3) for col in range(n))
    labels = labels_from_groups(n, groups)
    assert verify_preorder(n, labels, groups)
    return labels, groups


def self_check():
    for count,expected in enumerate((1,1,2,4,9,21,51)):
        templates = list(page_templates(count))
        assert len(templates) == len(set(templates)) == expected
    # Independent exhaustive ordered assignments, rather than template decoding.
    for n,bound in ((1,3),(2,4)):
        possible = set()
        for groups in product(range(bound), repeat=3*n):
            if sorted(set(groups)) != list(range(max(groups)+1)):
                continue
            if any(groups[a] == groups[b] for a,b,_ in hinges(n)):
                continue
            labels = labels_from_groups(n, groups)
            if preorder_constraints(n, labels, groups):
                assert valid_stack(n, labels, rounded_order(n, groups))
                possible.add(labels)
        found = 0
        for bits in product('01', repeat=5*n-3):
            labels = ''.join(bits)
            result = find_preorder(n, labels, bound)
            assert (result is not None) == (labels in possible)
            found += result is not None
        print(f'width {n}: exhaustive <={bound}-group recognition agrees ({found} assignments)')
    for n in range(2,31):
        six_group_example(n)
    print('Six-group certificates and rounded stacks verified at every width 2..30.')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('n', nargs='?', type=int)
    parser.add_argument('labels', nargs='?')
    parser.add_argument('k', nargs='?', type=int, help='maximum number of ordered groups')
    parser.add_argument('--groups', nargs='+', type=int, help='verify a given row-major certificate')
    parser.add_argument('--example', type=int, metavar='N')
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    if args.check:
        self_check()
    elif args.example is not None:
        labels, groups = six_group_example(args.example)
        print(args.example, labels)
        print('groups:', *groups)
        print('stack:', *rounded_order(args.example, groups))
    elif args.n is None or args.labels is None:
        parser.error('supply N LABELS K, N LABELS --groups ..., --example N, or --check')
    else:
        try:
            if args.groups is not None:
                print('valid' if verify_preorder(args.n,args.labels,args.groups) else 'invalid')
            elif args.k is not None:
                groups = find_preorder(args.n,args.labels,args.k)
                print('no preorder within bound' if groups is None else 'groups: '+' '.join(map(str,groups)))
                if groups is not None:
                    print('stack:', *rounded_order(args.n,groups))
            else:
                parser.error('provide K or --groups')
        except ValueError as error:
            parser.error(str(error))


if __name__ == '__main__':
    main()
