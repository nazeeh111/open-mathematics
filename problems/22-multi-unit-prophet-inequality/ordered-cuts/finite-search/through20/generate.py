"""Find rational bounds and refine any overlapping pair."""
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction
import gzip
import json
from verify import archive,games,pairs,replay
from search import discover

def find(args):
    k,n,level=args
    return discover(k,n,16+6*level,10**10,3+level,55+20*level,Fraction(1,6000*4**level))

def main():
    pending=set(games)
    records={}
    with ProcessPoolExecutor(max_workers=3) as pool:
        for level in range(5):
            for rec in pool.map(find,[(k,n,level) for k,n in sorted(pending)]):
                records[rec["k"],rec["n"]]=rec
            bounds={key:replay(v)[2:] for key,v in records.items()}
            pending=set()
            for k,n in pairs:
                if bounds[k,n+1][0]>bounds[k,n][1]:
                    raise ValueError(("reversal",k,n,records[k,n],records[k,n+1]))
                if bounds[k,n][0]<=bounds[k,n+1][1]:
                    pending.update(((k,n),(k,n+1)))
            archive.write_bytes(gzip.compress(json.dumps([records[key] for key in games],separators=(",",":")).encode(),mtime=0))
            print(f"Level {level}: {len(pending)} games need refinement",flush=True)
            if not pending:return
    raise RuntimeError("remaining overlaps")

if __name__=="__main__":main()
