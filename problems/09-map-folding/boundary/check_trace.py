"""Cross-check the bit decoder, interval table and generated Lean input."""
from argparse import ArgumentParser
from itertools import product
from pathlib import Path

from certificate import lean
from flat import fold, outlines
from interval import compass, derive, trials
from queries import bits


def check():
    if not __debug__:
        raise ValueError("Assertions are required.")
    for length in range(14):
        expected = set()
        if length % 3 == 1:
            for letters in product("ENWS", repeat=(length-1)//3):
                word = "".join(letters)
                for t in (0, 1):
                    arg = bits(word, t)
                    expected.add(arg)
                    assert compass(arg) == word
        for raw in product("01", repeat=length):
            code = "".join(raw)
            assert (compass(code) is not None) == (code in expected)
    print("All 16,383 bit strings through length 13 have the expected decoding.")
    seen = {}
    count = 0
    for n in range(1, 8):
        for letters in product("ENWS", repeat=n-1):
            word = "".join(letters)
            want = fold(word)
            assert [w for k, w in trials(word)] == list(outlines(word))
            for t in (0, 1):
                code = bits(word, t)
                got = derive(code)
                assert (got is not None) == want, (word, t)
                count += 1
                if got is not None:
                    _, trial, root = got
                    nodes = list(root.walk())
                    assert len(nodes) + sum(e.rule == "pass" for e in nodes) == len(trial)
                    for entry in nodes:
                        seen.setdefault(entry.rule, code)
    print(f"All {count:,} locally valid inputs through seven columns agree with flat.py.")
    assert derive("0000010001001") is None
    enws = "1110101111010"
    assert derive(enws)[:2] == (7, "CCNRRCNCSRS")
    assert (Path(__file__).resolve().parents[1] / "lean" / "ENWSTrace.lean").read_text() == (
        "\n".join(lean(enws)) + "\n")
    print("ENWS agrees with the archived Lean certificate.")
    from closure import ORDER_136
    from returns import read

    data = read(ORDER_136).bits
    assert len(data) == 406
    large = "\n".join(lean(data, separate=True)) + "\n"
    assert large.count("\ntheorem h") == 234
    assert (Path(__file__).resolve().parents[1] / "lean" / "LargeInput.lean").read_text() == large
    print("The 234-step proof was regenerated from the order of the 136 columns.")
    expected_rules = {"leaf", "pass", "free", "skip_left"}
    expected_rules.update(f"{action}_{sign}" for sign in ("pos", "neg")
                          for action in ("skip", "middle", "upper", "lower"))
    assert set(seen) == expected_rules
    return list(dict.fromkeys(seen.values()))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--lean", type=Path, metavar="FILE",
                        help="write proofs covering all rule variants to a new Lean file")
    args = parser.parse_args()
    samples = check()
    if args.lean:
        with args.lean.open("x", encoding="utf-8") as out:
            print("import WordWrite", file=out)
            for i, code in enumerate(samples):
                proof = "\n".join(lean(code)).replace("import WordWrite\n", "")
                print(proof.replace(".Example", f".Trial{i}"), file=out)
        print(f"Wrote {len(samples)} examples covering all twelve rule variants.")
