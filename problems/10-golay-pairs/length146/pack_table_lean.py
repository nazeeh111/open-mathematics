"""Encode the exact CRT TSV as eight little-endian, 73-bit-limb Lean naturals."""
from pathlib import Path
import argparse

def encoded(data):
    fields=[tuple(int(v,16) for v in line.split()) for line in data.decode('ascii').splitlines()]
    assert len(fields)==2044 and all(len(row)==4 for row in fields)
    columns=[[],[]]
    for axis in range(4):
        x=y=0
        for j,(a,b,c,d) in enumerate(fields[axis*511:(axis+1)*511]):
            assert 0<=a<512 and 0<=c<512 and 0<=b<2**64 and 0<=d<2**64
            x|=((a<<64)|b)<<(73*j);y|=((c<<64)|d)<<(73*j)
        columns[0].append(x);columns[1].append(y)
    out=['-- Generated from the production CRT table by pack_table_lean.py.','namespace FoldTableData']
    for key,items in zip(('direct','inverse'),columns):
        out += [f'def {key} : Nat → Nat']
        out += [f'  | {i} => 0x{v:x}' for i,v in enumerate(items)]+['  | _ => 0','']
    out+=['end FoldTableData','']
    return '\n'.join(out).encode()

if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__);cli.add_argument('input',type=Path)
    cli.add_argument('output',type=Path);cli.add_argument('--check',action='store_true')
    a=cli.parse_args();data=encoded(a.input.read_bytes())
    if a.check:assert a.output.read_bytes()==data
    else:a.output.write_bytes(data)
