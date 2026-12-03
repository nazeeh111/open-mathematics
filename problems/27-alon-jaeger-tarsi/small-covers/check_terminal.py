"""Exact ordinary-shell certificate for terminal covers in ranks five through eight."""
import json
from pathlib import Path
from ten_cover import kraw, shell

data = json.loads(Path(__file__).with_name("terminal.json").read_text())
for rank in (5, 6, 7, 8):
    n = 2*rank+2
    y = data[str(rank)]
    scale = 10**25
    if len(y) != n+3 or any(type(z) is not int for z in y):
        raise ValueError("Invalid multipliers")
    lower = y[-2]*5**rank + y[-1]*5**(n-rank)
    for side, dimension, distance in [(0,rank,7 if rank == 8 else 6), (1,n-rank,5)]:
        for j in range(n+1):
            coefficient = (sum(y[i]*kraw(n,i,j) for i in range(n+1)) if side == 0 else -5**rank*y[j]) + y[-2+side]
            residual = scale*int(side == 0 and j == n) - coefficient
            upper = min(shell(n,j), 5**dimension) if j >= distance else 0
            lower += residual if j == 0 else min(0, residual*upper)
    if lower <= 0:
        raise ValueError("Failed positivity")
    print(rank, lower, scale)
