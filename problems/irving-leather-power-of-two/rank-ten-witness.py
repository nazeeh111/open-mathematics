"""Extract a 250-matching, exact-rank-ten record from the full cut-chain run."""
from pathlib import Path
import runpy
import sys

here=Path(__file__).resolve().parent
tools=runpy.run_path(str(here/'rank-eleven-classes.py'))
for line in Path(sys.argv[1]).read_text().splitlines():
    value,*codes=map(int,line.split())
    if value!=250:continue
    cuts,rank=tools['cut_data'](list(map(tools['decode'],codes)))
    if rank==10:
        print('complete 1 cut_rank 10 cut_count',cuts,'maximum',value)
        print('cycles',*codes)
        break
else:
    raise ValueError('no exact-rank-ten 250 witness')
