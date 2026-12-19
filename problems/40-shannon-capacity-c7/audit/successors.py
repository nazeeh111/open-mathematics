#!/usr/bin/env python3
"""Compare the replayed numbers against the trees of all pinned Sparks heads.

This identifies identical inputs. Run replay.py to verify the codes themselves.
The optional Git checks require only commits and trees, no extra worktrees.
"""
from hashlib import sha1, sha256
from pathlib import Path
import argparse
import json
import subprocess

ROOT = Path(__file__).resolve().parents[1]
REMOTE = "https://github.com/zpsparks2026/falsifai-c7-shannon-capacity.git"
UPDATE = "updates/2026-12-07/certificate.json"


def git(*args):
    return subprocess.check_output(["git", *map(str, args)], text=True)


def blob(data):
    return sha1(b"blob %d\0" % len(data) + data).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("folder", type=Path)
    parser.add_argument("--trees", type=Path, help="local bare repository for Git verification")
    parser.add_argument("--fetch", action="store_true", help="fetch missing trees")
    parser.add_argument("--current", action="store_true", help="compare live heads with snapshot")
    args = parser.parse_args()
    known = json.loads((ROOT / "data/sparks-heads.json").read_text())
    replays = json.loads((ROOT / "data/replays.json").read_text())
    heads = {}
    seen = {}
    for label, path in [("sparks", "certificate.json"), ("x002", UPDATE)]:
        data = (args.folder / "sparks" / path).read_bytes()
        if path == UPDATE:
            assert data == (args.folder / "dec7" / path).read_bytes()
        assert sha256(data).hexdigest() == replays[label]["sha256"]
        assert replays[label]["dimension"] == 700
        assert replays[label]["input"] == "sparks/" + path
        seen[path] = blob(data)
    assert seen == known["blobs"]
    for key, record in known["branches"].items():
        heads["refs/heads/" + key] = record["commit"]
    if args.current:
        lines = git("ls-remote", "--heads", REMOTE).splitlines()
        actual = {s[1]:s[0] for s in map(str.split, lines)}
        if heads != actual:
            raise ValueError(("recheck changed branches", sorted(set(actual.items()) ^ set(heads.items()))))
        print("current heads agree", len(heads))
    if args.fetch and not args.trees:
        parser.error("--fetch requires --trees")
    if args.trees:
        if args.fetch and not (args.trees / "HEAD").exists():
            git("init", "--bare", "--quiet", args.trees)
        prefix = ["--git-dir", args.trees]
        assert git(*prefix, "rev-parse", "--is-bare-repository").strip() == "true"
        checked = {}
        for key, record in known["branches"].items():
            rev = record["commit"]
            if rev not in checked:
                if args.fetch:
                    exists = subprocess.run(
                        ["git", *prefix, "--no-lazy-fetch", "cat-file", "-e", rev + "^{tree}"],
                        stderr=subprocess.DEVNULL,
                    )
                    if exists.returncode:
                        git(*prefix, "fetch", "--filter=blob:none", "--no-tags", "--depth=1", REMOTE, rev)
                lines = git(*prefix, "ls-tree", "-r", rev).splitlines()
                result = {}
                for line in lines:
                    columns, path = line.split("\t", 1)
                    if path.split("/")[-1] == "certificate.json":
                        result[path] = columns.split()[2]
                checked[rev] = result
            assert checked[rev] == {k:seen[k] for k in record["files"]}
            assert "certificate.json" in checked[rev]
            print("PASS", key, rev, len(checked[rev]))
    print("PASS replayed input digests", seen)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    main()
