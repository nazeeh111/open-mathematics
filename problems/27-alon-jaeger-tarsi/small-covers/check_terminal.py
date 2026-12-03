"""Exact ordinary-shell certificate for terminal covers in ranks five through eight."""
import json
from pathlib import Path
from ten_cover import kraw, shell

data = {}
for filename in ("terminal.json", "terminal-circuits.json"):
    data.update(json.loads(Path(__file__).with_name(filename).read_text()))
for rank in range(5, 11):
    n = 2*rank+2
    y = data[str(rank)]
    scale = 10**25
    if len(y) != n+3 or any(type(z) is not int for z in y):
        raise ValueError("Invalid multipliers")
    lower = y[-2]*5**rank + y[-1]*5**(n-rank)
    for side, dimension, distance in [(0,rank,7 if rank >= 8 else 6), (1,n-rank,5)]:
        for j in range(n+1):
            coefficient = (sum(y[i]*kraw(n,i,j) for i in range(n+1)) if side == 0 else -5**rank*y[j]) + y[-2+side]
            target = (1, 5) if rank >= 9 else (0, n)
            residual = scale*int((side, j) == target) - coefficient
            upper = min(shell(n,j), 5**dimension) if j >= distance else 0
            lo = int(j == 0)
            if j == 0:
                upper = 1
            if rank >= 9 and side == 0:
                if j == n:
                    upper = 0
                if j == n-1:
                    q, r = divmod(rank+1, 3)
                    lo = n*(4-r)*4**(rank-q-1)
            lower += min(lo*residual, residual*upper)
    threshold = {9: 544, 10: 300}.get(rank, 0)
    if lower <= threshold*scale:
        raise ValueError("Failed positivity")
    print(rank, lower, scale)
