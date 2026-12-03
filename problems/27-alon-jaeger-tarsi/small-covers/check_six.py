"""Count short projective dependencies in each rank-twelve split presentation."""
import json
from pathlib import Path
from ten_cover import equations

certificates = json.loads(Path(__file__).with_name("short-six.json").read_text())
scale = 10**32
for relation in range(5, 14):
    rows, rhs, bounds, _ = equations(12, relation)
    cells = [(side, i, j) for side in range(2) for i in range(13) for j in range(14)]
    for weights, minimum in [((12, 13), 0), ((11, 13), 12*4**8), ((12, 12), 13*4**8)]:
        k = cells.index((0, *weights))
        bounds[k] = (minimum, bounds[k][1] if minimum else 0)
    y = certificates[str(relation)]
    if len(y) != len(rows) or any(type(x) is not int for x in y):
        raise ValueError("Invalid multipliers")
    lower = sum(a*b for a,b in zip(y, rhs))
    for (side,i,j), col, (lo,hi) in zip(cells, zip(*rows), bounds):
        residual = scale*int(side == 1 and 5 <= i+j <= 6) - sum(a*b for a,b in zip(y,col))
        lower += min(lo*residual, hi*residual)
    directions = -(-lower // (4*scale))
    if directions < (43 if relation == 5 else 53):
        raise ValueError("Lower bound failed")
    print(relation, directions)
