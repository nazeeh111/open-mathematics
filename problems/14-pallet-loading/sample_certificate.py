"""Sparse rejection certificates for the all-scale sample test.

A certificate is a tuple of three groups, each a tuple of at most 32
distinct rows. A row is (first, kind, denominator, numerator). first
is True for the short unit and False for the transposed long unit.
Kinds 0 and 1 bound the two heights from above. Kind 2 tests their
interpolation. Fractions are reduced. The checker accepts only actual
bend and crossing rows, never caller-supplied linear coefficients.

The fixed domain includes the grid caps, branch thresholds, height
order and all original coordinate bounds. In particular, dropping
ratio rows never leaves an unbounded program for sample_lattice.
"""
from math import gcd

from sample_lattice import lattice_point
from sample_split import _board, _bounded, _rows


_EMPTY = ((), (), ())


def _code(index, kind, m, z):
    g = gcd(m,z)
    return (index == 0, kind, m//g, z//g)


def _codes(index, x, y):
    for z,i,j in x.first:
        yield _code(index, 2, i+j, z)
    for w,_,d in y.bends:
        yield _code(index, 0, d, w)
        yield _code(index, 1, d, w)


def _branches(board, n):
    """Reconstruct all three domains without real or integer projections.

    Equivalently these are the three modes of Sampling.choices. A flag
    is True if the system uses its original width, False for its height.
    Empty intervals are retained in their natural positions.
    """
    s,t = (x.slope*y.base for x,y in board.systems)
    for flags in ((True,True), (t<s,s<=t), (False,False)):
        lo,hi = max(0,n-board.vertical),min(n,board.horizontal)
        fixed = []
        available = {}
        for index,((x,y),width) in enumerate(zip(board.systems,flags)):
            threshold = x.slope*y.base
            if width:
                hi = min(hi,threshold)
            else:
                lo = max(lo,threshold+1,n-y.slope*x.base)
                x,y = y,x
            nonnegative,step,*rows = _rows(x,y,n,not width,index)
            fixed.extend((nonnegative,step))
            # Zero-ratio upper rows keep both coordinates bounded even
            # when the selected subsystem has unconstrained directions.
            for j in (0,1):
                bound = (x.base+j)*y.base
                fixed.append(tuple(int(i==1+2*index+j) for i in range(5))+(bound,))
            codes = tuple(_codes(index,x,y))
            if len(codes)!=len(rows) or len(set(codes))!=len(codes):
                raise ArithmeticError("ratio rows and codes disagree")
            available.update(zip(codes,rows))
        if lo > hi:
            yield None
        else:
            yield _bounded(lo,hi,fixed),available


def _infeasible(fixed, rows):
    return lattice_point([*fixed,*rows]) is None


def _core(fixed, available):
    # Upper rows at zero are already present in the fixed domain.
    codes = [code for code in available if code[-1]]
    if not _infeasible(fixed, (available[c] for c in codes)):
        return None
    # Delete redundant inequalities. A row needed now remains necessary
    # after further deletions, so one pass yields an inclusion-minimal set.
    kept = []
    while codes:
        code = codes.pop()
        if not _infeasible(fixed, (available[c] for c in kept+codes)):
            kept.append(code)
    if len(kept)>32:
        raise ArithmeticError("integer Helly bound exceeded")
    return tuple(reversed(kept))


def exclusion(W,H,a,b,n):
    """Return a rejection certificate, or None when some split passes."""
    board = _board(W,H,a,b,n)
    if n <= max(board.horizontal,board.vertical):
        return None
    if not board.systems:
        return _EMPTY
    proof = []
    for branch in _branches(board,n):
        group = () if branch is None else _core(*branch)
        if group is None:
            return None
        proof.append(group)
    return tuple(proof)


def _well_formed(proof):
    if type(proof) is not tuple or len(proof)!=3:
        return False
    for group in proof:
        if type(group) is not tuple or len(group)>32:
            return False
        for row in group:
            if (type(row) is not tuple or len(row)!=4 or type(row[0]) is not bool
                    or any(type(t) is not int for t in row[1:])):
                return False
        if len(set(group)) != len(group):
            return False
    return True


def verify(W,H,a,b,n,proof):
    """Check every branch using only its fixed bounds and selected rows.

    Empty intervals require empty groups. Wrong types, repeats, oversized
    groups and rows outside their own recomputed list are rejected.
    No split search, witness generation or projection bound is used.
    """
    board = _board(W,H,a,b,n)
    if not _well_formed(proof) or n <= max(board.horizontal,board.vertical):
        return False
    if not board.systems:
        return proof == _EMPTY
    for branch,group in zip(_branches(board,n),proof):
        if branch is None:
            if group:
                return False
            continue
        fixed,available = branch
        if not group or any(code not in available for code in group):
            return False
        if not _infeasible(fixed, (available[c] for c in group)):
            return False
    return True
