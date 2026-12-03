"""Uniform reduction to targets with distant sensitivity and spectral masks."""
from math import ceil, log

from address_mask import AddressMatrix
from orbit_learner import Tree


def padding_matrix(n):
    if n < 1:
        raise ValueError("positive base dimension required")
    r = 256 * (2*n + 1).bit_length()
    return AddressMatrix(r.bit_length(), tuple(range(1, r+1)))


def gadget(matrix, point):
    r = len(matrix.columns)
    address = matrix.address(point & ((1 << r) - 1))
    return (point >> (r + address)) & 1


def freeze(tree, n, aux, correction):
    pending, result = [tree], []
    while pending:
        node = pending.pop()
        if isinstance(node, int):
            one = result.pop()
            zero = result.pop()
            result.append(Tree(bit=node, zero=zero, one=one))
        elif node.bit < 0:
            result.append(Tree(label=node.label ^ correction))
        elif node.bit >= n:
            pending.append(node.one if aux & (1 << (node.bit-n)) else node.zero)
        else:
            pending.extend([node.bit, node.one, node.zero])
    return result[0]


def reduce_learning(oracle, n, leaves, error, promised_learner, rng):
    """promised_learner(oracle,dimension,leaf_bound,error,rng) returns a Tree."""
    if leaves < 1 or not 0 < error < 1:
        raise ValueError("invalid budget or error")
    matrix = padding_matrix(n)
    r = len(matrix.columns)
    width = r + (1 << matrix.dimension)
    data = (1 << n) - 1

    def lifted(x):
        return oracle(x & data) ^ gadget(matrix, x >> n)

    candidates = []
    for _ in range(4):
        tree = promised_learner(lifted, n+width, leaves << (r+1), error/16, rng)
        aux = rng.getrandbits(width)
        candidates.append(freeze(tree, n, aux, gadget(matrix, aux)))
    mistakes = [0]*len(candidates)
    for _ in range(ceil(8*log(96)/error**2)):
        x = rng.getrandbits(n)
        target = oracle(x)
        for i, tree in enumerate(candidates):
            mistakes[i] += tree(x) != target
    return candidates[min(range(len(candidates)), key=mistakes.__getitem__)]
