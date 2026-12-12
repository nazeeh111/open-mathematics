"""Replay the final witness, all recorded comparisons, and encoder controls."""
from itertools import combinations
from random import Random
import json
from verify import (DATA, SEED, check, read, turn, mask, factor, unpack, verify,
                    physical, separated_rows, digits, near, bits)
from encode import Encoder


def reject(fn, *args):
    try:
        fn(*args)
    except ValueError:
        return
    raise RuntimeError("accepted invalid input")


def main():
    doc = read(DATA / "code.json.gz")
    report = verify(*unpack(doc), doc["M"], doc["lower"])
    check(json.loads(json.dumps(report)) == read(DATA / "verified.json"), "report")
    old = read(DATA / "replays.json")
    check(old[next(reversed(old))]["M"] == read(DATA / "comparison.json")["M"], "wrong comparator")
    prev, length = 134753, 10
    for name, entry in old.items():
        k, e = int(entry["M"]), entry["dimension"]
        check(k ** length > prev ** e, "nonincreasing replay at "+name)
        prev, length = k, e
        check(int(doc["M"]) ** e > k ** report["dimension"], "failed comparison "+name)
        p = int(entry["lower"].replace(".", ""))
        check(p**e < k * 10**(30*e) < (p+1)**e, "prior bracket")
    check(int(doc["M"])**10 > 134753**700, "length-ten comparison")

    # Critical orientation test. Without the prescribed turn these three
    # points all meet N, and in particular a specific word of NNN.
    raw, nnn = (16580,16580,15730), (1789,1789,1323)
    check(all(x in SEED[0] for x in raw) and all(x in SEED[1] for x in nnn), "seed")
    check(all((near(1<<x)>>y)&1 for x,y in zip(raw,nnn)), "raw control")
    check([mask(turn(x)) for x in raw] == [1,1,2], "orientation")
    check(report["side_counts"]["3"][1] == 12847295, "outside count")
    reject(physical,(0,1))
    reject(physical,(0,6))
    reject(physical,(0,0))
    reject(physical,(16807,))
    reject(separated_rows,[(1,2),(1,2)],lambda a,b:a!=b)
    reject(separated_rows,[(1,2),(2,)],lambda a,b:a!=b)

    enc=Encoder()
    reject(enc.word,-1)
    reject(enc.word,enc.size)
    rng=Random(700)
    transitions=enc.ends[enc.g.root]
    ranks={0,1,enc.size-2,enc.size-1}
    for p in rng.sample(transitions[:-1],32):
        ranks.update((p-1,p))
    ranks.update(rng.randrange(enc.size) for _ in range(50))
    words=[enc.word(i) for i in sorted(ranks)]
    for x,y in combinations(words,2):
        check(any((a-b)%7 in {2,3,4,5} for a,b in zip(x,y,strict=True)), "encoder sample")
    print("PASS",report["lower"],"full implicit separation, cross powers, orientation and",
          len(words),"sampled messages")


if __name__=="__main__":
    main()
