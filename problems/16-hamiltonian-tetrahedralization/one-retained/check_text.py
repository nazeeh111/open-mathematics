"""Match printed witnesses, route choices, and cell counts to the code."""

import re
from pathlib import Path

from erase import FIRST, LAST, MIDDLE
from routes import GAPS, RAW, ROWS, disk
from sharp import CANDIDATES


def printed(source, label):
    block = source.split(r"\label{tab:" + label + "}", 1)[1].split(r"\bottomrule", 1)[0]
    return [
        line.strip().removesuffix(r"\\")
        for line in block.splitlines()
        if line.strip().startswith("$") and "&" in line
    ]


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    source = (
        Path(__file__).resolve().parents[1].joinpath("one-retained.tex").read_text()
    )
    ids = source.split("I=\\{", 1)[1].split("\\}", 1)[0]
    assert tuple(map(int, ids.split(","))) == CANDIDATES
    paths = printed(source, "paths")
    seen = set()
    for text in paths:
        word, order, omission = [t.strip() for t in text.split("&")]
        pairs = word.strip("$")
        missing = re.findall(r"\\mathtt\{(.)\}", omission)
        alphabet = "ABCDEFGHIJKLMNOPQRSTUVWXYZa"
        gap = alphabet.index(missing[0]) if missing else None
        turns = disk(gap)[pairs]
        letters = " ".join(
            "".join(alphabet[i] for i in path) for path in turns.values()
        )
        assert order == r"\texttt{" + letters + "}"
        seen.add((pairs, gap))
    assert seen == {(w, None) for w in RAW} | {("02", i) for i in GAPS}
    assert len(paths) == len(seen)

    choices = [
        tuple(re.findall(r"\$(\d+)\$", row)) for row in printed(source, "routes")
    ]
    assert choices == ROWS
    totals = [
        [int(x) for x in re.findall(r"\d+", line)]
        for line in source.split("For three explicit examples", 1)[1].splitlines()
        if re.match(r"^[123] *&", line)
    ]
    for k, actual in enumerate(totals, 1):
        n = 57 * k + 23
        m = 2 * n - 4
        assert actual == [k, n, m, m - 5, m - 5 + k, m - 4]
    assert len(totals) == 3
    strings = re.findall(r"Z_[123]&=\\texttt\{([a-zA-Z]+)\}", source)
    assert len(strings) == 3
    lists = source.split(r"\item In the first piece visit", 1)[1].split(
        r"\end{enumerate}", 1
    )[0]
    orders = re.findall(r"\\begin\{aligned\}(.*?)\\end\{aligned\}", lists, re.DOTALL)
    assert len(orders) == 3
    aliases = {"L": "l", "M": "m", "N": "h", "S_0": "E", r"\texttt{aAB}": "aAB"}
    aliases.update({f"Z_{j + 1}": s for j, s in enumerate(strings)})
    for i in range(5):
        aliases[f"Q_{i}"] = f"q{i}"
        aliases[f"R_{i}"] = f"p{i}"
    for a in ("S", "C", "B"):
        aliases[a + "'"] = a + "3"
        aliases[a + "''"] = a + "4"
    for printed_list, computed in zip(orders, (FIRST, MIDDLE, LAST)):
        raw = re.sub(
            r"\\+|[,\s&.]+", " ", printed_list.replace(r"\texttt{aAB}", "texttt")
        )
        aliases["texttt"] = "aAB"
        assert [aliases[token] for token in raw.split()] == computed.split()
    assert source.count(r"\end{document}") == 1 and source.endswith("\\end{document}\n")
    print(
        "All 13 path rows, 11 construction rows, 3 fan orders and 3 example counts agree."
    )


if __name__ == "__main__":
    main()
