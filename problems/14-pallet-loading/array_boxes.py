"""Check an explicit list of grid and array boxes, then select a single tile.

Coordinates of records use the board reduced by the gcd of the tile lengths.
Reader.tile_at returns original units. The verifier never expands the grids
inside an array, or the tiles inside a grid. Its work is polynomial in the
explicit list length and the bit lengths. Use cyclic.py alongside this file.
"""
from bisect import bisect_right, bisect_left
from dataclasses import dataclass
from math import gcd

from cyclic import Array, Grid, normalized, verify_array


@dataclass(frozen=True)
class ArrayBox:
    x: int
    y: int
    pattern: Array


def _grid_index(grid, rank):
    i, j = divmod(rank, grid.columns)
    return (grid.x + j*grid.w, grid.y + i*grid.h, grid.w, grid.h)


def _array_index(box, a, b, rank):
    z = box.pattern
    length = z.R + z.T
    first = z.N*z.C // (a*b)
    cut = first * length * z.T
    if rank < cut:
        block, tile = divmod(rank,first)
        row, residue = divmod(block,z.T)
    else:
        other = z.D*z.M // (a*b)
        block, tile = divmod(rank-cut,other)
        row, residue = divmod(block,z.R)
        residue += z.T
    column = (residue-row)%length
    x,y,w,h = _grid_index(z.grid_at(column,row,a,b),tile)
    return box.x+x,box.y+y,w,h


class Reader:
    def __init__(self, A,B,a,b,n, records):
        W,H,a0,b0,_ = normalized(A,B,a,b,n)
        self.a,self.b,self.scale = a0,b0,gcd(a,b)
        self.n = n
        if type(records) not in (list,tuple) or not records:
            raise ValueError("expected a nonempty record list")
        self.records = tuple(records)
        totals, events = [], []
        count = 0
        for i, item in enumerate(self.records):
            if type(item) is Grid:
                if not all(type(q) is int and q>0 for q in (item.w,item.h,item.columns,item.rows)):
                    raise ValueError("invalid grid parameters")
                if (item.w,item.h) not in ((a0,b0),(b0,a0)):
                    raise ValueError("invalid orientation")
                w,h = item.w*item.columns,item.h*item.rows
                count += item.columns*item.rows
            elif type(item) is ArrayBox and type(item.pattern) is Array:
                z = item.pattern
                if not all(type(q) is int and q>0 for q in (z.R,z.T,z.N,z.D,z.M,z.C)):
                    raise ValueError("invalid array parameters")
                if z.N<=z.D or z.M<=z.C:
                    raise ValueError("expected two positive cyclic differences")
                w,h = z.width,z.height
                qty, rem = divmod(z.area_covered, a0*b0)
                if rem or not verify_array(w,h,a0,b0,qty,z):
                    raise ValueError("invalid array")
                count += qty
            else:
                raise ValueError("unknown record")
            x,y = item.x,item.y
            if type(x) is not int or type(y) is not int or not (0 <= x < x+w <= W and 0 <= y < y+h <= H):
                raise ValueError("box outside reduced board")
            events.extend(((x,1,y,y+h,i),(x+w,0,y,y+h,i)))
            totals.append(count)
        if count < n:
            raise ValueError("too few tiles")
        active = []
        for _, start, y, top, i in sorted(events):
            interval = (y,top,i)
            j = bisect_left(active,interval)
            if start:
                if (j and active[j-1][1]>y) or (j<len(active) and active[j][0]<top):
                    raise ValueError("overlap between boxes")
                active.insert(j,interval)
            else:
                if j==len(active) or active[j]!=interval:
                    raise ValueError("unbalanced boundary events")
                active.pop(j)
        self.totals = tuple(totals)
        self.available = count

    def tile_at(self, rank):
        if type(rank) is not int or not 0<=rank<self.n:
            raise IndexError(rank)
        i = bisect_right(self.totals,rank)
        rank -= self.totals[i-1] if i else 0
        item = self.records[i]
        t = (_grid_index(item,rank) if type(item) is Grid else
             _array_index(item,self.a,self.b,rank))
        return tuple(x*self.scale for x in t)


def verify(A,B,a,b,n,records):
    try:
        Reader(A,B,a,b,n,records)
        return True
    except ValueError:
        return False
