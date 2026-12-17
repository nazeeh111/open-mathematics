"""Probe complete mixed-radix carries on both native implementations."""
from pathlib import Path
import sys
from verify import native, sample, table, unrank
from math import prod


if __name__=='__main__':
    root=Path(sys.argv[1])
    binaries=Path(sys.argv[2]).resolve()
    for u in (16,13,38):
        path=root/f'table{u}'
        rows=table(path,u)
        total=prod(map(len,rows))
        carry=2*total//3
        expected=[sample(*unrank(rows,x)) for x in range(carry-2,carry+2)]
        native(binaries,u,path,carry-2,expected)
        print('carry passed',u,carry,expected,flush=True)
