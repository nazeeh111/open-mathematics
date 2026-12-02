"""Project hexadecimal triangular masks, one per input line, to the tensor quotient."""
from pathlib import Path
import struct
import sys
import zlib


def load(path=None):
    raw = zlib.decompress(Path(path or Path(__file__).with_name("quotient.z")).read_bytes())
    count, dim = struct.unpack_from("<II",raw)
    width = (dim+7)//8
    if len(raw) != 8+count*width:
        raise ValueError("invalid tensor projection size")
    return dim, [int.from_bytes(raw[i:i+width],"little") for i in range(8,len(raw),width)]


def apply(columns, mask):
    if mask < 0 or mask.bit_length()>len(columns):
        raise ValueError("mask outside tensor basis")
    value=0
    while mask:
        bit=mask & -mask
        value ^= columns[bit.bit_length()-1]
        mask ^= bit
    return value


if __name__ == "__main__":
    _,cols = load()
    for line in sys.stdin:
        if line.strip():
            print(hex(apply(cols,int(line.strip(),16))))
