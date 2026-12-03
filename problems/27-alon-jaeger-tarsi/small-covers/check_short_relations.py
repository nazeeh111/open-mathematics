"""Lower-bound short dual words of a hypothetical first failing one-extra-form list."""
from pathlib import Path
import json
from ten_cover import equations

for rank, cutoff in [(11, 5), (12, 7)]:
    n = 2*rank + 1
    rows, rhs, bounds, _ = equations(rank, 0)
    bounds[n] = (0, 0)
    q, r = divmod(rank, 3)
    bounds[n-1] = (n*(4-r)*4**(rank-q-1), bounds[n-1][1])
    cert = json.loads(Path(__file__).with_name(f"circuit{rank}.json").read_text())
    scale, weights = cert["scale"], cert["multipliers"]
    if cert["d"] != cutoff or type(scale) is not int or scale <= 0 or len(weights) != len(rows) or any(type(x) is not int for x in weights):
        raise ValueError("Invalid certificate")
    lower = sum(x*b for x, b in zip(weights, rhs))
    for i, ((lo, hi), col) in enumerate(zip(bounds, zip(*rows))):
        objective = int(n+1+5 <= i <= n+1+cutoff)
        residual = scale*objective - sum(x*a for x, a in zip(weights, col))
        lower += min(residual*lo, residual*hi)
    directions = -(-lower // (4*scale))
    if directions < {11: 59, 12: 167}[rank]:
        raise ValueError("Insufficient bound")
    print(rank, cutoff, directions, lower, scale)
