"""Read and verify a finite DAG of recursive chain packings.

This module does not import the construction or use the corner inequalities.
Each chain node gives its reduced dimensions and local side-grid tile
width A. With the other tile side B its signed gaps are (A*alpha-f*B,
d*A-B*beta). On a grid leaf tile_width is the width of its own tiles.
Child -1 means an empty gap.  A node with no runs is a single complete grid.

The root is last.  Each other node must be referenced, possibly more than
once.  The fixed input-linear limits cover the certificates in tight-corners.tex.
For the reader, node dimensions are normalized.  tile() scales back to the
original units and uses zero-based indices.  No step or tile list is expanded.
"""
from dataclasses import dataclass
from math import gcd
from typing import NamedTuple


class Step(NamedTuple):
    """One signed gap, optionally repeated. Child indices are zero-based."""

    alpha: int
    beta: int
    copies: int = 1
    child: int = -1


class Node(NamedTuple):
    """A reduced board. Empty steps specify a single completely filled grid."""

    width: int
    height: int
    tile_width: int
    steps: tuple[Step, ...]


class Tile(NamedTuple):
    x: int
    y: int
    width: int
    height: int


class _Box(NamedTuple):
    x: int
    y: int
    right: int
    top: int
    unit: int        # Zero for an empty gap or a filled child.
    child: int = -1


class _Group(NamedTuple):
    copies: int
    per_copy: int
    first: tuple[_Box, ...]
    second: tuple[_Box, ...]


class _Plan(NamedTuple):
    count: int
    groups: tuple[_Group, ...]


def _require(condition):
    if not condition:
        raise ValueError("invalid recursive chain certificate")


def _box_count(box, plans, area):
    if box.unit:
        return (box.right - box.x) * (box.top - box.y) // area
    return 0 if box.child < 0 else plans[box.child].count


def _at(first, second, offset):
    if not offset:
        return first
    return _Box(*(x + (y - x) * offset for x, y in zip(first[:4], second[:4])),
                first.unit, first.child)


@dataclass(frozen=True, slots=True)
class Packing:
    """Dimensions, area per tile and waste use the reduced units. tile() scales back."""

    width: int
    height: int
    scale: int
    area: int
    _plans: tuple[_Plan, ...]

    @property
    def count(self):
        return self._plans[-1].count

    @property
    def waste(self):
        return self.width * self.height - self.count * self.area

    def tile(self, index):
        """Return the indicated tile in original, unscaled coordinates."""
        if type(index) is not int or not 0 <= index < self.count:
            raise IndexError(index)
        x = y = 0
        node = len(self._plans) - 1
        while True:
            for group in self._plans[node].groups:
                total = group.copies * group.per_copy
                if index >= total:
                    index -= total
                    continue
                offset, index = divmod(index, group.per_copy)
                for first, second in zip(group.first, group.second):
                    box = _at(first, second, offset)
                    n = _box_count(box, self._plans, self.area)
                    if index >= n:
                        index -= n
                        continue
                    x += box.x
                    y += box.y
                    if box.unit:
                        w, h = box.unit, self.area // box.unit
                        row, column = divmod(index, (box.right - box.x) // w)
                        s = self.scale
                        return Tile((x + column * w) * s, (y + row * h) * s,
                                    w * s, h * s)
                    node = box.child
                    break
                else:
                    raise ArithmeticError("invalid group count")
                break
            else:
                raise ArithmeticError("invalid node count")


def _node_plan(node, certificate, plans, referenced, area):
    W, H, A, steps = node
    B = area // A

    def checked_total(boxes):
        result = 0
        for box in boxes:
            x, y, right, top, unit, child = box
            _require(0 <= x <= right <= W and 0 <= y <= top <= H)
            if unit:
                _require((right - x) % unit == (top - y) % (area // unit) == 0)
            elif child >= 0:
                source = certificate[child]
                _require((source.width, source.height) == (right - x, top - y))
                _require(source.width < W or source.height < H)
            result += _box_count(box, plans, area)
        return result

    if not steps:
        grid = (_Box(0, 0, W, H, A),)
        total = checked_total(grid)
        return _Plan(total, (_Group(1, total, grid, grid),))

    f = W * pow(B, -1, A) % A
    d = H * pow(A, -1, B) % B
    R = (W - f * B) // A
    T = (H - d * A) // B
    _require(R >= 0 and T >= 0)
    runs = []
    max_index = max(W, H)
    for step in steps:
        _require(type(step) is Step and len(step) == 4 and all(type(z) is int for z in step))
        alpha, beta, copies, child = step
        _require(-max_index <= alpha <= max_index and -max_index <= beta <= max_index)
        _require(0 < copies <= W * H and -1 <= child < len(plans))
        if child >= 0:
            referenced[child] = True
        s, t = A * alpha - f * B, d * A - B * beta
        _require(s * t >= 0 and abs(s) <= W and abs(t) <= H)
        P, Q = max(0, -(alpha // B)), max(0, -(beta // A))
        R -= copies * (alpha + B * P)
        T -= copies * (beta + A * Q)
        runs.append((P, Q, step, s, t))
    runs.sort(key=lambda r: (-r[0], r[1]))
    _require(R % B == T % A == 0)
    left = R // B
    end = T // A
    _require(left >= max(r[0] for r in runs) and end >= max(r[1] for r in runs))

    # The preceding central rectangle ends at X and starts at y.
    # v_0 = left, v_i = P_i.  The height indices are u_(i-1) = Q_i and u_l = end.
    X = f * B + left * area
    y = 0
    initial = (_Box(0, 0, X, d * A + runs[0][1] * area, B),)
    count = checked_total(initial)
    groups = [_Group(1, count, initial, initial)]
    waste = 0
    for i, (P, Q, step, s, t) in enumerate(runs):
        alpha, beta, copies, child = step
        advance_x = A * (alpha + B * P)
        advance_y = B * (beta + A * Q)
        after = runs[i + 1][1] if i + 1 < len(runs) else end

        def boxes(offset):
            old_xmax = X + offset * advance_x
            old_ymin = y + offset * advance_y
            old_xmin = old_xmax - f * B - (left if offset == 0 else P) * area
            old_ymax = old_ymin + d * A + Q * area
            new_xmax = old_xmax + advance_x
            new_ymin = old_ymin + advance_y
            new_xmin = new_xmax - f * B - P * area
            new_ymax = new_ymin + d * A + (after if offset == copies - 1 else Q) * area
            _require(new_xmin - old_xmax == s and old_ymax - new_ymin == t)
            _require(old_xmin <= new_xmin and old_ymax <= new_ymax)
            return (
                _Box(old_xmin, old_ymax, new_xmin, H, A),
                _Box(old_xmax, 0, new_xmax, new_ymin, A),
                _Box(new_xmin, new_ymin, new_xmax, new_ymax, B),
                _Box(min(old_xmax, new_xmin), min(old_ymax, new_ymin),
                     max(old_xmax, new_xmin), max(old_ymax, new_ymin), 0, child),
            )

        # The first and last step can have exceptional central dimensions.
        # In the interior every endpoint is affine and every area quadratic.
        # Checking three consecutive values certifies a constant per-step
        # total.  The last endpoint checks all affine containment bounds.
        intervals = [(0, 1)]
        if copies > 2:
            intervals.append((1, copies - 1))
        if copies > 1:
            intervals.append((copies - 1, copies))
        for start, stop in intervals:
            size = stop - start
            first = boxes(start)
            total = checked_total(first)
            second = boxes(start + 1) if size > 1 else first
            if size > 1:
                _require(checked_total(second) == total)
            if size > 2:
                _require(checked_total(boxes(start + 2)) == total)
                last = boxes(stop - 1)
                _require(checked_total(last) == total)
                _require(tuple(_at(x, z, size - 1) for x, z in zip(first, second)) == last)
            count += size * total
            groups.append(_Group(size, total, first, second))

        loss = s * t - (plans[child].count * area if child >= 0 else 0)
        _require(loss >= 0)
        waste += copies * loss
        X += copies * advance_x
        y += copies * advance_y
        left = P

    _require(X == W and y + d * A + end * area == H)
    _require(W * H == waste + count * area)
    return _Plan(count, tuple(groups))


def read_corners(width, height, side1, side2, certificate):
    """Read a valid chain DAG or raise ValueError. No corner formula is assumed."""
    values = width, height, side1, side2
    _require(all(type(x) is int and x > 0 for x in values))
    scale = gcd(side1, side2)
    W, H, a, b = (x // scale for x in values)
    _require(min(a, b) > 1 and W > 0 and H > 0)
    bits = sum(x.bit_length() for x in values)
    _require(type(certificate) is tuple and 1 <= len(certificate) <= 512 * bits)
    referenced = [False] * len(certificate)
    remaining = 1024 * bits
    plans = []
    for node in certificate:
        _require(type(node) is Node and len(node) == 4 and all(type(x) is int for x in node[:3]))
        _require(0 < node.width <= W and 0 < node.height <= H)
        _require(node.tile_width in (a, b) and type(node.steps) is tuple)
        remaining -= len(node.steps)
        _require(remaining >= 0)
        plans.append(_node_plan(node, certificate, plans, referenced, a * b))
    _require(certificate[-1][:2] == (W, H) and all(referenced[:-1]))
    return Packing(W, H, scale, a * b, tuple(plans))


def verify_corners(width, height, side1, side2, requested, certificate):
    """Certify at least requested tiles. False only rejects this certificate."""
    if type(requested) is not int or requested <= 0:
        return False
    try:
        return read_corners(width, height, side1, side2, certificate).count >= requested
    except ValueError:
        return False
