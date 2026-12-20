"""Independent physical, sweep and interval checks for small widths."""
from itertools import product
from pathlib import Path
import sys
from flat import fold
from sweep import ray

if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions are required")
    out, limit = Path(sys.argv[1]), int(sys.argv[2])
    assert fold("") and ray("")
    for n in range(2, min(limit, 7)+1):
        good=set((out/f"good{n}").read_text().split())
        for letters in product("NESW", repeat=n-1):
            w="".join(letters)
            assert fold(w)==ray(w)==(w in good),w
        print(n, len(good), "positive, both additional algorithms agree",flush=True)
