"""Bounded geometric audit of the inverse-area proof.

Use PYTHONPATH pointing to the project's 14-pallet-loading folder. The
arithmetic decisions in inverse_areas.py do not depend on this file.
"""
from types import SimpleNamespace

from area_program import AreaPlan, Packet, _intersect, _require
from panel_replay import check_partition, replay


def _stream(owner, D):
    for original in owner.original:
        piece = original
        while piece and piece.w >= D:
            piece, right = owner.right(piece, D)
            while right:
                right, next_rect = owner.top(right, min(D, right.h))
                yield Packet(owner, next_rect)
        while piece and piece.h >= D:
            piece, top = owner.top(piece, D)
            yield Packet(owner, top, True)
        while piece:
            width = 1 << (piece.w.bit_length() - 1)
            piece, right = owner.right(piece, width)
            yield Packet(owner, right)


def overlaps(first, second, D):
    left, right = _stream(first, D), _stream(second, D)
    p, q = next(left, None), next(right, None)
    while p is not None and q is not None:
        n = min(p.area, q.area)
        if p.width <= q.width:
            yield _intersect(p, q, n)
        else:
            yield [(g, f) for f, g in _intersect(q, p, n)]
        if not p.area:
            p = next(left, None)
        if not q.area:
            q = next(right, None)
    _require(p is None and q is None, "unequal projection areas")


def verify_plan(plan, *, limit=100):
    """Check the geometry by an independent rectangle sweep, including turned panels."""
    plan.children.clear()
    out = replay(plan, limit=limit)
    loss = plan.k
    if plan.compress:
        direct = plan.full.stop * plan.D
        _require(sum(u for u, _ in plan.children) + direct == loss, "unaccounted local loss")
        loss = sum(w * h for _, _, w, h in out.holes)
    outside = SimpleNamespace(a=plan.a, b=plan.b, W=plan.W, H=plan.H, k=loss)
    n = check_partition(outside, out.grids, out.holes)
    _require(n * plan.a * plan.b + loss == plan.W * plan.H, "area")
    return len(out.grids), len(out.holes), sum(s for _, s in plan.children)
