"""Exact integer JSON for the research files, with exclusive publication.

The inputs are trusted local research data. Large integers use Decimal
only to convert to or from base ten. The interpreter's global digit
limit is unchanged. Never round a certificate through a JSON float.
"""

from decimal import Decimal
import json
import os
from pathlib import Path
import tempfile


def integer_text(n):
    return format(Decimal(n), "f")


def rational_text(q):
    num = integer_text(q.numerator)
    return num if q.denominator == 1 else num + "/" + integer_text(q.denominator)


def read_file(path):
    return json.loads(Path(path).read_bytes(), parse_int=lambda v: int(Decimal(v)))


def encode(value, sort=False):
    """Preserve JSON types and key order without a large-int string conversion."""
    try:
        return json.dumps(value, sort_keys=sort, separators=(",", ":"), allow_nan=False)
    except ValueError:
        if type(value) is int:
            return integer_text(value)
        if type(value) in (list, tuple):
            return "[" + ",".join(encode(x, sort) for x in value) + "]"
        if type(value) is dict and all(type(k) is str for k in value):
            keys = sorted(value) if sort else value
            return (
                "{"
                + ",".join(encode(k) + ":" + encode(value[k], sort) for k in keys)
                + "}"
            )
        raise


def write_once(path, data):
    """Link a closed, completely encoded temporary file or check existing data."""
    path = Path(path)
    content = (encode(data) + "\n").encode("utf-8")

    def agrees():
        if encode(read_file(path), True) != encode(data, True):
            raise ValueError(f"{path} contains different data")

    if path.exists():
        agrees()
        return
    path.parent.mkdir(exist_ok=True, parents=True)
    with tempfile.NamedTemporaryFile(
        dir=path.parent, suffix=".part", delete=False
    ) as f:
        tmp = Path(f.name)
    try:
        tmp.write_bytes(content)
        try:
            os.link(tmp, path)
        except FileExistsError:
            agrees()
    finally:
        tmp.unlink()
