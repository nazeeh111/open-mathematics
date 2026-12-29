"""Common bounds, certificate and indexed layout for all Two sweeps methods.

Both orientations are considered. Bounds refer to the input after gcd
normalization and wall flooring. No wall compaction is required.
The public grid coordinates use normalized units in the input axis order.
"""
from dataclasses import dataclass

from cyclic import Grid, normalized
from grouped_sweeps import GroupedReader, Plan, plans
from interlaced_columns import _upper
from linear_sweeps import Certificate, Reader, _problem, certificates
from sweep_thresholds import ThresholdReader, threshold


@dataclass(frozen=True)
class Witness:
    method: str
    swapped: bool
    order: int
    count: int


def bounds(A,B,u,v):
    """Return a necessary upper count and the best selected sufficient plan.

    Either component may be None. A gap between the counts is inconclusive.
    """
    exact=threshold(A,B,u,v)
    if exact is not None:
        return exact.count,Witness("threshold",False,0,exact.count)
    upper=best=None
    for swapped,x,y in ((False,A,B),(True,B,A)):
        args=x,y,u,v
        t=_problem(*args)
        if t is None:
            continue
        cap=_upper(t)
        upper=cap if upper is None else min(upper,cap)
        for choice in (*certificates(*args),*plans(*args)):
            method=choice.method if type(choice) is Certificate else "grouped"
            if best is None or choice.count>best.count:
                best=Witness(method,swapped,choice.order,choice.count)
    if best is not None and best.count>upper:
        raise ArithmeticError("inconsistent sweep bounds")
    return upper,best


def verify(A,B,u,v,N,plan):
    """Check a positive request without materializing the indexed packing."""
    normalized(A,B,u,v,N)
    return (type(plan) is Witness and type(plan.swapped) is bool
            and type(plan.method) is str and type(plan.order) is int
            and type(plan.count) is int and N<=plan.count
            and plan==bounds(A,B,u,v)[1])


class Schedule:
    """Access the layout of the selected plan or raise if none is available."""
    def __init__(self,A,B,u,v,*,plan=None):
        if plan is None:
            plan=bounds(A,B,u,v)[1]
        if not verify(A,B,u,v,1,plan):
            raise ValueError("no matching sweep plan")
        self.plan=plan
        if plan.swapped:
            A,B=B,A
        if plan.method=="threshold":
            self.reader=ThresholdReader(A,B,u,v)
        elif plan.method=="grouped":
            self.reader=GroupedReader(A,B,u,v,Plan(plan.order,plan.count))
        else:
            cert=Certificate(plan.method,plan.order,plan.count)
            self.reader=Reader(A,B,u,v,cert)
        self.frames=self.reader.frames
        self.count=self.reader.count
        if self.count!=plan.count:
            raise ArithmeticError("different counts in the verifier and reader")

    def parts(self,i):
        return self.reader.parts(i)

    def runs(self,i,j):
        return self.reader.runs(i,j)

    def grid_at(self,i,j,r=0):
        g=self.reader.grid_at(i,j,r)
        if self.plan.swapped and g is not None:
            return Grid(g.y,g.x,g.h,g.w,g.rows,g.columns)
        return g
