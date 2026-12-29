"""Explicit targets. Every input address and every graph is named.

For graph tests use integer bit masks with row x in positions xB,...,(x+1)B-1.
For the large shared pool pass a data function data(j) for zero-based names j.
The constructions do not require writing a full truth table.
"""
from functools import cache
from math import comb, isqrt

from flat import irreducible, multiply
from trees import bits, demand


def graph_parameters(B):
    demand(B >= 8 and B.bit_count() == 1, 'power of two at least eight')
    b = B.bit_length()-1
    t = (B-4)//b
    d = b*t+4
    return b, t, d, B**t


@cache
def field(B):
    b = B.bit_length()-1
    mod = irreducible(b)
    return tuple(tuple(multiply(a, x, mod) for x in range(B)) for a in range(B))


def graph(B, p):
    """One polynomial, low coefficient in the low bits. Return its d sites."""
    b, t, d, terms = graph_parameters(B)
    demand(0 <= p < terms, 'polynomial index')
    products = field(B)
    mask = 0
    for x in range(d):
        value = 0
        for j in reversed(range(t)):
            value = products[value][x] ^ ((p >> (b*j)) & (B-1))
        mask |= 1 << (B*x+value)
    return mask


def winners(B, z):
    """Yield polynomial indices until the caller has enough."""
    _, _, d, total = graph_parameters(B)
    demand(0 <= z and z.bit_length() <= d*B, 'graph word')
    if any(not (z >> (i*B)) & ((1 << B)-1) for i in range(d)):
        return
    for p in range(total):
        if not graph(B,p) & ~z:
            yield p


def vote_trap(B, z, cutoff, data):
    """Kane's unique-term rule with graph terms and an independent cutoff."""
    _, _, d, _ = graph_parameters(B)
    demand(0 <= cutoff and cutoff.bit_length() <= d*B, 'cutoff word')
    if 2*cutoff.bit_count() < d*B:
        return 0
    terms = winners(B,z)
    p = next(terms, None)
    if p is None:
        return 0
    if next(terms, None) is not None:
        return 1
    return int(data(p))


def rank(x):
    """Rank among same-weight words ordered as increasing integers."""
    return sum(comb(i.bit_length()-1, j) for j,i in enumerate(bits(x), 1))


def pair(m, length, z):
    """Complementary layers use the same rank. The pair number is colex."""
    demand(0 <= z and z.bit_length() <= length and 2*z.bit_count() != length,
           'the selected layer must have a distinct complement')
    if 2*z.bit_count() > length:
        z ^= (1 << length)-1
    k = rank(z) % comb(m, 2)
    j = (1+isqrt(1+8*k))//2
    return k-comb(j,2), j


def mode(q, i, j):
    """0 and 1 denote constants. I or J denotes the choosing block."""
    weight, b = i+j, (i-q)%8
    if weight == 2*q:
        if b in (1,6):
            return 'J'
        if b == 4:
            return 'I'
        return 0
    if weight == 2*q+1:
        if b in (2,7):
            return 'J'
        if b == 4:
            return 'I'
        return 1
    return int(weight > 2*q)


def slot(q, x, data):
    """One slot on 4q+1 controls with the low 2q bits in I."""
    demand(q >= 2 and 0 <= x and x.bit_length() <= 4*q+1, 'slot input')
    i, j = x & ((1 << (2*q))-1), x >> (2*q)
    action = mode(q, i.bit_count(), j.bit_count())
    if isinstance(action, int):
        return action
    length, word = (2*q, i) if action == 'I' else (2*q+1, j)
    a, b = pair(1 << (q//2), length, word)
    return int((x.bit_count() == 2*q+1)+int(data(a))+int(data(b)) >= 2)


def shared(q, u, control, data, balance):
    """The full balanced example. Controls are listed in slot order.

    balance: integer 0 through 3, in binary order 00,01,10,11.
    data: callable on the same set of m positions for every single slot.
    """
    demand(q >= 2 and 1 <= u and u*u <= q and 0 <= balance < 4, 'invalid scale')
    B = 1 << (u-1).bit_length()
    r = 1 if u < 32 else B*graph_parameters(B)[2]
    demand(len(control) == r, 'wrong number of slots')
    if balance in (0,3):
        return int(balance == 3)
    dual = balance == 1
    mask = ((1 << (4*q+1))-1) if dual else 0
    panel = (lambda j: 1-int(data(j))) if dual else data
    z = sum(slot(q, x ^ mask, panel) << i for i,x in enumerate(control))
    result = z if r == 1 else int(next(winners(B,z), None) is not None)
    return result ^ int(dual)
