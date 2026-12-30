"""Check the 1,247 packets of the supplement's complete diagram."""

import re
from pathlib import Path

from two_tracks import block

source = Path(__file__).with_name("two-tracks.tex").read_text()
packets = []
for row in re.findall(
    r"\\packetrow\{(upright|across)\}\{([0-9]+)\}\{([0-9]+)\}\{([0-9]+)\}\{([0-9]+)\}\{([0-9]+)\}",
    source,
):
    color, x, y, w, h, n = row
    x, y, w, h, n = map(int, (x, y, w, h, n))
    assert (w, h) == ((4, 321) if color == "upright" else (3, 305))
    for k in range(n):
        packets.append((x, x + w, y + k * h, y + (k + 1) * h))
assert len(packets) == 1247
for index, (x, right, y, top) in enumerate(packets):
    i, j = divmod(index, 29)
    B, prior, e = block(3, 1, i, j)
    assert (x, right - x, y, top - y) == (
        3 * i + e,
        3 + int(B),
        305 * j + prior * 16,
        305 + int(B) * 16,
    )
    assert 0 <= x < right <= 145 and 0 <= y < top <= 9005
    for l, r, d, u in packets[:index]:
        assert right <= l or r <= x or u <= y or top <= d
print("Diagram verified, all", len(packets), "packets separated")
