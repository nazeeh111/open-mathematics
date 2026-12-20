"""Optional comparison with the cited Git objects. No network requests."""
import json
import re
from pathlib import Path
import subprocess
import sys

from check import read_network
from projections import require

HERE = Path(__file__).resolve().parent
HUNTER = "96e784d9736f0b83e18eec700bb753a74ec03fc6"
CURRENT = "9b1b79ba22746e79b4d3b95e0f0df19e3431f264"
LEAPS = "5322d04ee2f8e7b8151d62d16b6473c26f955f8d"


def blob(repo, revision, filename):
    return subprocess.check_output(["git", "-C", repo, "show", f"{revision}:{filename}"])


def audit(hunter, leaps):
    networks = HERE / "networks"
    get = lambda name: blob(hunter, HUNTER, name)
    require(get("LICENSE") == (networks/"LICENSE").read_bytes(), "license text")
    require(blob(hunter, CURRENT, "LICENSE") == get("LICENSE"), "license changed")
    tables = ("sorting_networks", "sorting_networks_extended")
    html = {rev: [blob(hunter, rev, base+".html").decode() for base in tables]
            for rev in (HUNTER, CURRENT)}
    for name in [str(i) for i in range(2, 19)] + ["size16", "size18", "eldenk17"]:
        n = int(name.removeprefix("size").removeprefix("eldenk"))
        path = networks / (name+".txt")
        depth = len(path.read_text().splitlines())
        rows = read_network(path, n, depth)
        size = sum(map(len, rows))
        flat = [list(ab) for row in rows for ab in row]
        versions = (CURRENT,) if name == "eldenk17" else (HUNTER,)
        if n == 18:
            versions = (HUNTER, CURRENT)
        for rev in versions:
            data = json.loads(blob(hunter, rev, f"Networks/Sorters/Sort_{n}_{size}_{depth}.json"))
            require((data["N"], data["L"], data["D"], data["nw"]) == (n, size, depth, flat),
                    f"SorterHunter network {name}")
            if name == "eldenk17":
                require(data["author"] == "Dogac Eldenk", "unexpected author")
            if n >= 16:
                for table in html[rev]:
                    section = table.split(f'<tr id="N{n}L{size}D{depth}">')[1].split("</tr>")[0]
                    body = section.split('class="mono">')[1].split('</p>')[0]
                    found = [[tuple(map(int, pair)) for pair in re.findall(r"\((\d+),(\d+)\)", line)]
                             for line in body.split("<br>") if '(' in line]
                    require(rows == found, f"HTML layers {name} at {rev}")
                    if name == "eldenk17":
                        require("Doğaç Eldenk" in section, "HTML credit")
        if n >= 17 and name.isdigit():
            filename = (f"certificates/sorting-network-depth/"
                        f"sorting-network-depth-{n}-upper-{depth}.yml")
            source = blob(leaps, LEAPS, filename).decode().splitlines()
            first = source.index("  data: |")+1
            found = [[tuple(map(int, p.split(","))) for p in line.split()]
                     for line in source[first:first+depth]]
            require(rows == found, f"Leaps in Bounds witness {name}")
        print(f"N{n}L{size}D{depth} matches the pinned source")


if __name__ == "__main__":
    if len(sys.argv) != 3:
        sys.exit("usage: python3 sources.py PATH_TO_SORTERHUNTER PATH_TO_LEAPS_IN_BOUNDS")
    audit(*sys.argv[1:])
