import itertools
import random
import unittest
from fractions import Fraction

from orbit_learner import Tree
from xor_padding import address_value, prune_address, reduce_learning


class XorPadding(unittest.TestCase):
    def test_implement_address(self):
        for k in (1, 2):
            for y in range(1 << (1 << k)):
                for a in range(1 << k):
                    self.assertEqual(address_value((y << k) | a, k), (y >> a) & 1)

    def test_derivative_obstruction(self):
        # Given the address, a predictor for the changed label may depend
        # arbitrarily on the chosen payload bits. Compute its exact optimum.
        k, m = 2, 4
        for size in range(m+1):
            for kept in itertools.combinations(range(m), size):
                mask = sum(1 << j for j in kept)
                for i in range(k):
                    errors = 0
                    for a in range(m):
                        hist = {}
                        for y in range(1 << m):
                            aux = (y << k) | a
                            change = address_value(aux,k) ^ address_value(aux ^ (1 << i),k)
                            hist.setdefault(y & mask, [0, 0])[change] += 1
                        errors += sum(min(counts) for counts in hist.values())
                    self.assertGreaterEqual(2 * errors, (m-size) * (1 << m))

    def test_restriction_and_selection(self):
        # Calls 1--3 intentionally return a bad candidate. The final call
        # simulates an exact black box for this known literal base function.
        calls = []
        def learner(oracle, dimension, leaf_bound, accuracy, rng):
            n, k, m = 1, 3, 8
            self.assertEqual((dimension, leaf_bound, accuracy),
                             (n+k+m, 2*m*2, Fraction(1,16)))
            calls.append(True)
            for point in range(1 << dimension):
                self.assertEqual(oracle(point), (point & 1) ^ address_value(point >> n, k))
            if len(calls) < 4:
                return Tree(label=0)
            def build(a, depth):
                if depth == k:
                    branches = [Tree(bit=0, zero=Tree(label=v), one=Tree(label=1^v))
                                for v in (0,1)]
                    return Tree(bit=n+k+a, zero=branches[0], one=branches[1])
                return Tree(bit=n+depth, zero=build(a,depth+1),
                            one=build(a | (1 << depth),depth+1))
            return build(0,0)
        tree = reduce_learning(lambda x: x & 1, 1, 2, Fraction(1,2), learner, random.Random(7))
        self.assertEqual(len(calls), 4)
        self.assertEqual([tree(0),tree(1)], [0,1])
        self.assertEqual(tree.leaves(), 2)

    def test_pruning_exact_size_and_error_constants(self):
        k, m, n = 2, 4, 1
        def lifted_literal(a, depth):
            if depth == k:
                bases = [Tree(bit=0, zero=Tree(label=v), one=Tree(label=v^1))
                         for v in (0,1)]
                return Tree(bit=n+k+a, zero=bases[0], one=bases[1])
            return Tree(bit=n+depth, zero=lifted_literal(a,depth+1),
                        one=lifted_literal(a | (1 << depth),depth+1))
        full = lifted_literal(0, 0)
        for aux in range(1 << (k+m)):
            pruned = prune_address(full,n,k,aux)
            self.assertEqual(pruned.leaves() * 2*m, full.leaves())
            self.assertEqual([pruned(0),pruned(1)], [0,1])

        # Base target 1 and a constant padded predictor. Every leaf misses
        # the addressed payload. The empty fallback has error twice the padded error.
        approx = Tree(label=0)
        mistakes = decoded_mistakes = 0
        for aux in range(1 << (k+m)):
            mistakes += approx(aux << n) != (1 ^ address_value(aux,k))
            decoded_mistakes += prune_address(approx,n,k,aux)(0) != 1
        self.assertEqual(2*mistakes, decoded_mistakes)
        self.assertEqual(decoded_mistakes, 1 << (k+m))

    def test_repeated_tests_and_unary_nodes(self):
        n, k = 2, 1
        leaf = Tree(label=1)
        repeat = Tree(bit=n, zero=leaf, one=leaf)
        shallow = Tree(bit=n, zero=repeat, one=repeat)
        keep = Tree(bit=1, zero=Tree(label=0), one=leaf)
        after_address = Tree(bit=n+k, zero=keep, one=keep)
        deep = Tree(bit=n, zero=after_address, one=after_address)
        partial = Tree(bit=0, zero=shallow, one=deep)
        for aux in range(8):
            self.assertEqual(prune_address(shallow,n,k,aux), Tree(label=0))
            result = prune_address(partial,n,k,aux)
            if aux & 1:
                self.assertEqual(result, Tree(label=0))
                continue
            self.assertEqual(result.bit, 1)
            for x in range(4):
                self.assertEqual(result(x), keep(x) ^ address_value(aux,k))

    def test_joint_loss_and_size_for_arbitrary_trees(self):
        # All ordered depth-two trees over one base and three auxiliary bits,
        # allowing repeated queries, all leaf labels and every base target.
        n, k, m = 1, 1, 2
        for bits in itertools.product(range(n+k+m), repeat=3):
            for word in range(16):
                children = [Tree(label=(word >> j) & 1) for j in range(4)]
                tree = Tree(bit=bits[0], zero=Tree(bit=bits[1],zero=children[0],one=children[1]),
                            one=Tree(bit=bits[2],zero=children[2],one=children[3]))
                decoded = [prune_address(tree,n,k,aux) for aux in range(8)]
                for labels in range(4):
                    errors = before = size = 0
                    for aux, candidate in enumerate(decoded):
                        size += candidate.leaves()
                        for x in range(2):
                            truth = (labels >> x) & 1
                            before += tree(x | (aux << n)) != (truth ^ address_value(aux,k))
                            errors += candidate(x) != truth
                    self.assertLessEqual(errors,2*before)
                    # E[size] <= L/(2m) + 2e, including the empty fallback.
                    self.assertLessEqual(size, 8*tree.leaves()//(2*m) + before)

    def test_two_gadget_decoder(self):
        n, k, copies = 1, 1, 2
        def build(i, parity):
            if i == copies:
                return Tree(bit=0, zero=Tree(label=parity), one=Tree(label=parity^1))
            first = n + 3*i
            branches = [Tree(bit=first+1+a, zero=build(i+1,parity),
                             one=build(i+1,parity^1)) for a in range(2)]
            return Tree(bit=first,zero=branches[0],one=branches[1])
        full = build(0,0)
        partial = Tree(bit=0,zero=full,one=Tree(label=0))
        for tree in [full, partial, Tree(label=1)]:
            before = errors = size = 0
            for aux in range(64):
                correction = address_value(aux,k) ^ address_value(aux >> 3,k)
                decoded = prune_address(tree,n,k,aux,copies)
                size += decoded.leaves()
                for x in range(2):
                    before += tree(x | (aux << n)) != (x ^ correction)
                    errors += decoded(x) != x
                if tree is full:
                    self.assertEqual(decoded.leaves() * 4**copies, tree.leaves())
            self.assertLessEqual(errors,2*before)
            self.assertLessEqual(size, 64*tree.leaves()//(4**copies) + before)
