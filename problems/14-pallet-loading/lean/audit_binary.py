"""Compare the full binary reader, including empty and zero-padded fields."""
import io
import json
import sys
from contextlib import redirect_stdout
from itertools import product

import audit_ram


def binary(n):
    return format(n, "b")[::-1]


def emit(fields, code, ok, ticks, peak):
    digits = sum(map(len, fields))
    reading = 8*digits + 56
    if not all("1" in s for s in fields):
        ticks = 0
        peak = max((int(s[::-1] or "0", 2) for s in fields), default=0)
        ok = False
    ticks += reading
    peak = max(2, peak, ticks)
    out = [*fields, code, str(int(ok)), str(ticks), str(peak),
           str(ticks * (peak.bit_length()+1)**2)]
    print(json.dumps(out, separators=(",", ":")))


def main():
    buffer = io.StringIO()
    with redirect_stdout(buffer):
        audit_ram.samples()
    for index, line in enumerate(buffer.getvalue().splitlines()):
        row = json.loads(line)
        fields = list(map(binary, row[:5]))
        digits = "".join(map(str, row[18:]))
        emit(fields, digits, row[5], row[6], row[7])
        if index < 40:
            for field in range(5):
                fields[field] += "0"*(13+index+field)
            emit(fields, digits, row[5], row[6], row[7])
    for slot, empty, code in product(range(5), ("", "0", "000"), ("", "11", "0", "01"*17)):
        fields = [binary(2**211 + i) for i in range(5)]
        fields[slot] = empty
        emit(fields, code, False, 0, 0)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run without -O")
    main()
