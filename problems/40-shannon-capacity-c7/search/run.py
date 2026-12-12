"""Checkpointed deterministic improvement of one independent family at a time.

Usage: run.py INPUT.json.gz ENGINE DIRECTORY ROUNDS WIDTH...
The cache key includes the actual previous book, executable and search budget.
A completed no-change round ends that width. The original code stays intact.
"""
import json
import subprocess
import sys
from hashlib import sha256
from pathlib import Path
from export import write_book
from refine import read, improve, encode, expand, side, save
from verify import check, Grammar, root_floor
from replay import compress


def digest(data):
    return sha256(data).hexdigest()


def resume(doc, engine, work, key, cap, budget=5000):
    rows = expand({"books": {key: doc['books'][key]}, "factors":doc['factors']})[key]
    binary_hash = digest(engine.read_bytes())
    code_hash = digest(Path(__file__).with_name("refine.py").read_bytes())
    for step in range(cap):
        state = encode({key:rows})
        token = digest(json.dumps([state, binary_hash, code_hash, budget]).encode())
        stem = work / (key+"-"+token)
        found = stem.with_suffix(".moves")
        if not found.exists():
            data = stem.with_suffix(".txt")
            with data.open("w") as stream:
                write_book(stream, state, key)
            pending = stem.with_suffix(".tmp")
            with data.open("r") as stream, pending.open("w") as out, stem.with_suffix(".log").open("w") as err:
                subprocess.run([str(engine), str(budget)], stdin=stream, stdout=out, stderr=err, check=True)
            pending.replace(found)
        if found.stat().st_size == 0:
            print(key, step+1, "no move", token, flush=True)
            break
        with found.open() as inp:
            new, count = improve(rows, inp)
        prev, cur = side(rows), side(new)
        check(cur>prev and cur[1]>=prev[1], "invalid step")
        print(key, step+1, len(new), count, cur, [a-b for a,b in zip(cur,prev)],token,flush=True)
        rows = new
        compress(work / (key+f"-round{step+1}.json.gz"), encode({key: rows}))
    return rows


def best_common(books):
    # Removing a special address means using the common family there.
    def mass(bs):
        return Grammar({"2":(134753,27512),**{k:side(r) for k,r in bs.items()}}).mass
    for key in list(books):
        if "," in key:
            test = {k:v for k,v in books.items() if k!=key}
            if mass(test)>=mass(books):
                books=test
    return books


def main():
    src, exe, target, cap, *keys=sys.argv[1:]
    engine=Path(exe).resolve()
    dest=Path(target)
    dest.mkdir(exist_ok=True, parents=True)
    doc=read(src)
    books=expand(doc)
    for key in keys:
        books[key]=resume(doc, engine, dest, key, int(cap))
    out = dest / 'best.json.gz'
    save(best_common(books),doc,out)


if __name__ == "__main__":
    main()
