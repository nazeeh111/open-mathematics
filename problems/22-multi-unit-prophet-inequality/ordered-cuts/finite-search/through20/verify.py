"""Certify the adjacent comparisons at shorter horizons 18 through 20."""
import gzip
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from search import replay, decimal_outward

pairs = [(k,n) for n in range(18,21) for k in range(2,n-3)]
games = sorted({(k,t) for k,n in pairs for t in (n,n+1)})
archive = HERE / "certificates.json.gz"

def main():
    with gzip.open(archive,"rt") as stream:
        records=json.load(stream)
    assert sorted((r["k"],r["n"]) for r in records)==games
    bounds={}
    for record in records:
        k,n,lo,hi=replay(record)
        bounds[k,n]=lo,hi
    gaps=[]
    for k,n in pairs:
        gap=bounds[k,n][0]-bounds[k,n+1][1]
        assert gap>0,(k,n)
        gaps.append((gap,k,n))
    gap,k,n=min(gaps)
    print(f"{len(gaps)} exact decreases; smallest lower bound {decimal_outward(gap,12)} at k={k}, T={n}.")

if __name__=="__main__":
    if not __debug__: raise SystemExit("Run without -O.")
    main()
