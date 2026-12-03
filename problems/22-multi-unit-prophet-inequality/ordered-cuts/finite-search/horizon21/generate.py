"""Discover the one additional shorter-horizon record needed at capacity 17."""
from fractions import Fraction
import gzip
import json
from verify import HERE, gap, search

if __name__=="__main__":
    row=search["discover"](17,21,20,10**10,4,75,Fraction(1,30000))
    assert gap(row)>0
    (HERE/"supplement.json.gz").write_bytes(gzip.compress(json.dumps([row],separators=(",",":")).encode(),mtime=0))
