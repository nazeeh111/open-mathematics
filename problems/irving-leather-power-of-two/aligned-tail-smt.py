"""Export necessary order-eight excess-witness cost splits as JSON."""

import json
from pathlib import Path
import re
import sys


def export(path):
    text = path.read_text()
    budgets = {
        int(e): int(bound) for e, bound in re.findall(r"^(\d+) (\d+)$", text, re.M)
    }
    if set(budgets) != set(range(8, 65)):
        raise ValueError("Incomplete order-eight budget replay")
    result = {str(e): [] for e in range(8, 65)}
    for line in text.splitlines():
        if not line.startswith("Remaining splits "):
            continue
        _, _, e, row = line.split(maxsplit=3)
        pairs = re.findall(r"\((\d+), (\d+), (\d+)\)", row)
        for a, b, bound in pairs:
            small, large, upper = map(int, (a, b, bound))
            if small > large or small + large != int(e) - 16 or upper <= 268:
                raise ValueError("Inconsistent split")
            result[e].append([small, large, upper])
    if max(budgets.values()) > 268 and not any(result.values()):
        raise ValueError("Missing the per-split section of the replay")
    # The reporter starts at E=60 because the input lower-budget tables already
    # exclude all smaller costs. Fail if this changes.
    if max(budgets[e] for e in range(8, 60)) > 268:
        raise ValueError(
            "The split report does not cover all potentially excessive budgets"
        )
    running = 268
    for e in range(8, 65):
        running = max([running] + [entry[2] for entry in result[str(e)]])
        if running < budgets[e]:
            raise ValueError(
                "Split certificates do not cover this reported budget bound"
            )
    return {
        "order": 8,
        "excess_count_at_least": 269,
        "entry_fields": ["smaller_cost", "larger_cost", "upper_bound"],
        "splits_by_exact_stable_pair_count": result,
    }


if __name__ == "__main__":
    default = Path(__file__).with_name("aligned-tail-splits.txt")
    print(
        json.dumps(
            export(Path(sys.argv[1]) if len(sys.argv) > 1 else default), indent=2
        )
    )
