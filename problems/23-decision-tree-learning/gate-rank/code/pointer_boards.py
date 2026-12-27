"""Finite model of the monotone pointer construction.

One board per cut is useful for testing on small cubes. The asymptotic
construction uses coded subsets of many boards. In both cases the
dictionary sent to Layout maps each cut to its selected board subset.
Indices of cells, vertices, boards and columns start at zero.
"""
from dataclasses import dataclass
from itertools import combinations, product

from trees import bits, demand


@dataclass(frozen=True)
class Certificate:
    edge: int
    boards: int
    # One header (cell number) per board, and the row of a zero in each
    # other column. Unused rows and board entries have placeholder zero.
    heads: tuple
    zeros: tuple


class Layout:
    def __init__(self, m, q, cuts=None):
        demand(m >= 2 and q >= 2 and not q & (q-1), 'grid')
        self.m, self.q = m, q
        self.edges = tuple((1 << i) | (1 << j) for i, j in combinations(range(m), 2))
        self.all = (1 << m)-1
        # Represent each unordered cut by its side missing the last vertex.
        words = range(1, 1 << (m-1))
        self.cuts = cuts or {y: 1 << (y-1) for y in words}
        demand(set(self.cuts) == set(words) and min(self.cuts.values()) > 0, 'cuts')
        self.B = max(self.cuts.values()).bit_length()
        self.d = q.bit_length()-1
        self.L = 3*self.d
        self.fixed = 2*m+self.B+2*self.d
        self.length = 4*self.L+2*(self.fixed+q*self.d)
        self.cells = self.B*q*q
        self.total = self.cells*self.length

    def accepts(self, edge, boards):
        return edge in self.edges and all(
            2*(boards & family).bit_count() > family.bit_count()
            for y, family in self.cuts.items() if self.cross(y, edge))

    @staticmethod
    def cross(y, edge):
        return (y & edge).bit_count() == 1

    def cut(self, y):
        if y >> (self.m-1):
            y ^= self.all
        return self.cuts.get(y, 0)

    def start(self, board, cell):
        return (board*self.q**2 + cell)*self.length

    def payload(self, cert, board):
        pos = [v.bit_length()-1 for v in bits(cert.edge)]
        # Use the integer vertex indices, each padded to m bits.
        val = pos[0] | pos[1] << self.m | cert.boards << (2*self.m)
        later = cert.boards & ~((2 << board)-1) or cert.boards
        link = cert.heads[(later & -later).bit_length()-1]
        val |= link << (2*self.m+self.B)
        for j, row in enumerate(cert.zeros[board]):
            val |= row << (self.fixed+j*self.d)
        return val

    def negative(self, zero_rows):
        """A word in the conditioning event with unused payload bits low."""
        x = 0
        for b, cols in enumerate(zero_rows):
            for col, r in enumerate(cols):
                for j in range(self.q):
                    off = self.start(b, j*self.q+col)
                    # Both default indicators use OR(u)=1 and AND(v)=0.
                    z = ((1 << self.L)-1) << self.L if j == r else 1
                    x |= (z | (1 << (2*self.L))) << off
        return x

    def install(self, x, c):
        """Replace exactly the header cells and preserve all other bits."""
        demand(self.accepts(c.edge, c.boards), 'inadmissible pair')
        for v in bits(c.boards):
            b = v.bit_length()-1
            off = self.start(b, c.heads[b])
            z = 1 | (((1 << self.L)-1) << (3*self.L))
            tag = self.payload(c, b)
            for j in range(self.fixed+self.q*self.d):
                z |= 1 << (4*self.L+2*j+((tag >> j) & 1))
            x = (x & ~(((1 << self.length)-1) << off)) | (z << off)
        return x

    def header(self, x, b, want=None):
        """Scan the candidate columns using the two budgets."""
        flags = []
        mask = (1 << self.L)-1
        for j in (range(self.q) if want is None else (want % self.q,)):
            su = sv = 0
            for r in range(self.q):
                raw = x >> self.start(b, r*self.q+j)
                u, v = raw & mask, ~(raw >> self.L) & mask
                su += (u & -u).bit_length()
                sv += (v & -v).bit_length()
                if not u or not v or max(su, sv) > 8*self.q:
                    break
            else:
                flags.append(j)
        if len(flags) != 1:
            return None
        j, = flags
        marks = []
        for r in range(self.q):
            raw = x >> (self.start(b, r*self.q+j)+2*self.L)
            lo, hi = raw & mask, ~(raw >> self.L) & mask
            if not lo and not hi:
                marks.append(r*self.q+j)
            elif not lo or not hi:
                return None
        if len(marks) == 1:
            return marks[0]
        return None

    def decode(self, x, b, cell):
        """Check one header and its zero witnesses, ignoring unused bits."""
        if cell is None:
            return None
        raw = x >> (self.start(b, cell)+4*self.L)
        val = 0
        for j in range(self.fixed+self.q*self.d):
            if j >= self.fixed and (j-self.fixed)//self.d == cell % self.q:
                continue
            z = (raw >> (2*j)) & 3
            if z not in (1, 2):
                return None
            val |= (z-1) << j
        i, j = val & self.all, (val >> self.m) & self.all
        if not i < j < self.m:
            return None
        edge = (1 << i) | (1 << j)
        boards = (val >> (2*self.m)) & ((1 << self.B)-1)
        link = (val >> (2*self.m+self.B)) & (self.q**2-1)
        for col in range(self.q):
            if col != cell % self.q:
                row = (val >> (self.fixed+col*self.d)) & (self.q-1)
                data = x >> self.start(b, row*self.q+col)
                if data & ((1 << (2*self.L))-1) != ((1 << self.L)-1) << self.L:
                    return None
        return edge, boards, link

    def lookup(self, x, b):
        """Detect a match through b. After locating the first header check only named columns."""
        addr = self.header(x, b)
        first = self.decode(x, b, addr)
        if first is None:
            return None
        e, D, _ = first
        if not D >> b & 1 or not self.accepts(e, D):
            return None
        board, cell = b, addr
        for _ in bits(D):
            if self.header(x, board, cell) != cell:
                return None
            entry = self.decode(x, board, cell)
            if entry is None or entry[:2] != (e, D):
                return None
            cell = entry[2]
            later = (D & ~((2 << board)-1)) or D
            board = (later & -later).bit_length()-1
        return e if cell == addr and board == b else None

    def pivotal(self, x, y):
        for v in bits(self.cut(y)):
            edge = self.lookup(x, v.bit_length()-1)
            if edge is not None:
                return int(y & edge == edge & -edge)
        return 0

    def certificates(self):
        """Enumerate for tiny independent truth-table checks only."""
        for edge, D in product(self.edges, range(1, 1 << self.B)):
            if not self.accepts(edge, D):
                continue
            local = [(cell, rows) for cell in range(self.q**2)
                     for rows in product(range(self.q), repeat=self.q)
                     if rows[cell % self.q] == 0]
            for choices in product(local, repeat=D.bit_count()):
                state = [(0, (0,)*self.q)]*self.B
                for v, data in zip(bits(D), choices):
                    state[v.bit_length()-1] = data
                a, b = zip(*state)
                yield Certificate(edge, D, a, b)
