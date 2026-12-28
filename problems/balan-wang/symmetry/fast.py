"""Numerical helper for searching shift-invariant measurement spaces."""

import ctypes as ct
from math import comb

import numpy as np

I = ct.c_int
M = np.ctypeslib.ndpointer(np.uint64, ndim=1, flags="C_CONTIGUOUS")
F = np.ctypeslib.ndpointer(np.float64, ndim=1, flags="C_CONTIGUOUS")


class Oracle:
    def __init__(self, path):
        self.lib = ct.CDLL(str(path.resolve()))
        self.lib.enumerate.argtypes = [I, M, I]
        self.lib.screen.argtypes = [I, F, M, I, I, ct.c_double, I, M]
        self.lib.enumerate.restype = I
        self.lib.screen.restype = I

    def sets(self, m):
        if not 2 <= m <= 16:
            raise ValueError("dimension out of range")
        n = 2 * m - 1
        count = (comb(n, m) // n + comb(m - 1, m // 2)) // 2
        a = np.empty(count, dtype=np.uint64)
        if self.lib.enumerate(m, a, count) != count:
            raise ValueError("orbit count mismatch")
        return a

    def screen(self, g, sets, keep=32, cutoff=1.001, stop_early=False):
        g = np.ascontiguousarray(g, dtype=np.float64)
        m = (len(g) + 1) // 2
        if len(g) != 2 * m - 1 or not np.isfinite(g).all() or len(sets) >= 2**31:
            raise ValueError("screen settings")
        out = np.zeros(keep, dtype=np.uint64)
        r = self.lib.screen(m, g, sets, len(sets), keep, cutoff, int(stop_early), out)
        if not 0 <= r <= keep:
            raise ValueError("invalid mask or dimension")
        return sorted(map(int, out[:r]))


def rows(masks, n):
    return np.array([[i for i in range(n) if mask >> i & 1] for mask in masks])
