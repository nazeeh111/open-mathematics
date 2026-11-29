"""Download the Dunfield–Gong census ZIP members by public byte range."""

import argparse
import binascii
import bz2
import csv
import io
from pathlib import Path
import struct
from subprocess import run
import zlib


SOURCE = "https://dataverse.harvard.edu/api/access/datafile/13283715"
MEMBERS = [
    ("manifolds", "plausible_knots.csv.bz2", 49828, 75008298, 74958318, 2443356653),
    ("status", "plausibly_slice.csv.bz2", 713232861, 868956306, 155723341, 2657035),
]
PRIORITY = [
    ("table16", "plausibly_slice_16.csv", 870174401, 872359048, 13418209, 2595800500),
    ("unknown-exact", "plausibly_unknown.csv", 868957745, 870174400, 7029556, 3224754685),
]
NINETEEN = (
    "geometries19", "plausible_knots_19.csv.bz2",
    75008299, 422743478, 347735024, 4052737090,
)


def extract(directory, key, filename, start, stop, size, crc):
    url = f"{SOURCE}?gbrecs=true&range_id={key}"
    path = directory / filename
    pending = path.with_suffix(".tmp")
    member = directory / f"{key}-entry"
    run(["curl", "-fLsS", "--range", f"{start}-{stop}", "-o", str(member), url], check=True)
    assert member.stat().st_size == stop - start + 1
    with member.open("rb") as response:
        header = response.read(30)
        fields = struct.unpack("<4s5H3I2H", header)
        magic, _, flags, method, _, _, member_crc, stored, size_disk, n, e = fields
        assert (magic, flags, member_crc, size_disk) == (b"PK\x03\x04", 0, crc, size)
        assert method in (0, 8)
        assert response.read(n).decode().endswith("/" + filename)
        response.read(e)
        remaining = stored
        computed_crc = 0
        decompressor = zlib.decompressobj(-15) if method == 8 else None
        with pending.open("wb") as f:
            while remaining:
                chunk = response.read(min(remaining, io.DEFAULT_BUFFER_SIZE * 64))
                if not chunk:
                    raise EOFError(filename)
                remaining -= len(chunk)
                data = decompressor.decompress(chunk) if decompressor else chunk
                f.write(data)
                computed_crc = binascii.crc32(data, computed_crc)
            if decompressor:
                tail = decompressor.flush()
                assert decompressor.eof
                f.write(tail)
                computed_crc = binascii.crc32(tail, computed_crc)
        assert computed_crc == crc
        assert pending.stat().st_size == size
    pending.replace(path)
    member.unlink()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path, default=Path(".work"), nargs="?")
    scope = parser.add_mutually_exclusive_group()
    scope.add_argument("--priority", action="store_true")
    scope.add_argument("--nineteen", action="store_true")
    args = parser.parse_args()
    args.directory.mkdir(parents=True, exist_ok=True)
    if args.nineteen:
        extract(args.directory, *NINETEEN)
        return
    for entry in ([MEMBERS[0], *PRIORITY] if args.priority else MEMBERS):
        extract(args.directory, *entry)
    if args.priority:
        with (
            (args.directory / "plausibly_slice_16.csv").open() as early,
            (args.directory / "plausibly_unknown.csv").open() as unknown,
            bz2.open(args.directory / "priority.bz2", "wt") as output,
        ):
            rows = csv.DictReader(early)
            writer = csv.DictWriter(output, fieldnames=rows.fieldnames, extrasaction="ignore")
            writer.writeheader()
            writer.writerows(rows)
            writer.writerows(
                row for row in csv.DictReader(unknown) if int(row["num_cross"]) in (17, 18)
            )


if __name__ == "__main__":
    main()
