"""Translate the archived chronological cycle codes to the splice verifier's input."""
from functools import cache
from pathlib import Path
import runpy
import sys

here = Path(__file__).resolve().parent
decode = runpy.run_path(str(here/'rank-twelve-check.py'))['decode']


@cache
def mask(code):
    return sum(1 << m for m in decode(int(code)))


with open(sys.argv[1]) as histories:
    for line in histories:
        score, *codes = line.split()
        print('history', len(codes), *map(mask, codes))
