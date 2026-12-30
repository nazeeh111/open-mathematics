#!/usr/bin/env python3
"""Encode the candidate collecting rules in Lean. No proof uses this program.

The input has one-based indices. A B line describes index, weight and
the indices of a defining bracket, or 0 0 for a mark. A C line records
the correction in an interchange of descending indices. Missing C lines
stand for the empty correction.
"""
from hashlib import sha256
from pathlib import Path
import sys


def read(path):
    basis, swaps = [], {}
    for n, line in enumerate(path.read_text(encoding='ascii').splitlines(), 1):
        tag, *raw = line.split()
        row = [int(s) for s in raw]
        if tag == 'B':
            i, weight, a, b = row
            if i != len(basis) + 1:
                raise ValueError(f"unordered basis at line {n}")
            if i <= 4:
                if (weight, a, b) != (1, 0, 0):
                    raise ValueError(f"invalid mark at line {n}")
            elif not (1 <= b < a < i and weight == basis[a-1][0] + basis[b-1][0]):
                raise ValueError(f"invalid parent pair at line {n}")
            basis.append((weight,a,b))
        elif tag == 'C':
            i, j, *tail = row
            if not (1 <= j < i <= len(basis) and (i,j) not in swaps and
                    tail == sorted(set(tail)) and tail and tail[0] > i and
                    tail[-1] <= len(basis) and
                    all(basis[k-1][0] >= basis[i-1][0] + basis[j-1][0] for k in tail)):
                raise ValueError(f"invalid interchange at line {n}")
            swaps[i,j] = tail
        else:
            raise ValueError(f"unexpected record at line {n}")
    if [w for w,_,_ in basis] != [
            i for i,d in enumerate([0,4,6,8,18,24,44,60,60,32,12]) for _ in range(d)]:
        raise ValueError("incorrect lower central dimensions")
    for i,(_,a,b) in enumerate(basis[4:],5):
        if swaps.get((a,b)) != [i]:
            raise ValueError(f"defining bracket {a},{b} does not give letter {i}")
    return basis, swaps


def row_tree(rows, start=0):
    if len(rows) == 1:
        return f"0x{rows[0]:x}"
    half = len(rows)//2
    split = start + half
    return ("(if i < " + str(split) + " then\n    " + row_tree(rows[:half], start) +
            "\n  else\n    " + row_tree(rows[half:],split) + ")")


def generate(path):
    basis, swaps = read(path)
    n = len(basis)
    weights = sum(w << (4*i) for i,(w,_,_) in enumerate(basis))
    pa = sum(max(a-1,0) << (9*i) for i,(_,a,_) in enumerate(basis))
    pb = sum(max(b-1,0) << (9*i) for i,(_,_,b) in enumerate(basis))
    rows = [0]*n
    for (i,j),tail in swaps.items():
        rows[i-1] |= sum(1 << (k-1) for k in tail) << (n*(j-1))
    return f"""import PCSpec

/-!
Candidate ordered commutator data, generated with make_pc_data.py.
Source SHA-256: {sha256(path.read_bytes()).hexdigest()}.
No statement about the order of a group is assumed in this file.
-/

namespace UniversalInvolutionGroup.PC

private def weights : Nat := 0x{weights:x}
private def leftParents : Nat := 0x{pa:x}
private def rightParents : Nat := 0x{pb:x}

def weight (i : Nat) : Nat := (weights >>> (4*i)) % 16
def leftParent (i : Nat) : Nat := (leftParents >>> (9*i)) % 512
def rightParent (i : Nat) : Nat := (rightParents >>> (9*i)) % 512

private def packedRow (i : Nat) : Nat :=
  {row_tree(rows)}

def correction (i j : Nat) : Nat := (packedRow i >>> (268*j)) % (2^268)

def table : Data 268 where
  weight i := weight i.val
  tail i j := correction i.val j.val

end UniversalInvolutionGroup.PC
"""


if __name__ == '__main__':
    source = Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name('pc-table.txt')
    sys.stdout.write(generate(source))
