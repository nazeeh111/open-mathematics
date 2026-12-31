#!/usr/bin/env python3
"""Find three layers, or write and check a split tree excluding them."""
import argparse
import json
from pathlib import Path
import sys

from three_layers import image, summarize, solve, check_rejection, ending_ok

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(1, str(ROOT))
from check import parse_rows


def describe(layer):
    return " ".join(f"{i+1},{j+1}" for i, j in layer)


def proof_for(n, prefix):
    words = image(n, prefix)
    summary = summarize(n, words)
    ending, negative = solve(summary)
    if ending is not None:
        return {"ending": [describe(row) for row in ending]}
    cuts, tree = negative
    return {"cuts": cuts, "tree": tree}


def verify(n, prefix, data):
    if not isinstance(data, dict):
        raise ValueError("expected a proof object")
    words = image(n, prefix)
    if set(data) == {"ending"}:
        if not isinstance(data["ending"], list) or not all(
                isinstance(r, str) for r in data["ending"]):
            raise ValueError("expected a list of three rows")
        rows = parse_rows(data["ending"], n, 3)
        if not ending_ok(words, rows):
            raise ValueError("the supplied rows fail on the cut image")
        return rows
    if set(data) == {"cuts", "tree"}:
        if not all(isinstance(value, list) for value in data.values()):
            raise ValueError("the negative certificate needs two lists")
        check_rejection(summarize(n, words), (data["cuts"], data["tree"]))
        return None
    raise ValueError("unexpected proof fields")


def read(n, path, depth):
    lines = Path(path).read_text(encoding="ascii").splitlines()
    if depth is None:
        depth = len(lines)
    if depth < 0 or depth > len(lines):
        raise ValueError("requested prefix does not exist")
    return parse_rows(lines[:depth], n, depth)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("width", type=int)
    parser.add_argument("file", type=Path)
    parser.add_argument("--layers", type=int, help="use only this many initial rows")
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--save", type=Path, help="write a verified certificate to a new file")
    group.add_argument("--check", type=Path, help="replay a saved certificate")
    args = parser.parse_args()
    if not __debug__:
        parser.error("use Python with assertions enabled")
    if args.width < 2:
        parser.error("use at least two wires")
    prefix = read(args.width, args.file, args.layers)
    if args.check:
        data = json.loads(args.check.read_text(encoding="ascii"))
    else:
        data = proof_for(args.width, prefix)
    rows = verify(args.width, prefix, data)
    if args.save:
        with args.save.open("x", encoding="ascii") as stream:
            json.dump(data, stream, separators=(",", ":"))
            print(file=stream)
    if rows is None:
        print("No three layers complete this prefix.")
        print(len(data["cuts"]), "local clauses and", len(data["tree"]), "tree entries checked.")
    else:
        print("A verified completion follows.")
        for row in rows:
            print(describe(row))


if __name__ == "__main__":
    main()
