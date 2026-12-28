"""Build or verify all finite certificates. The default mode does not write."""
import argparse
import gzip
from hashlib import sha256
import json
from pathlib import Path

import buckets
import deterministic
import graph
import independent
import markers
import ordered
import pools
import scales
import tensor
import threshold

HERE = Path(__file__).resolve().parent
LEDGER = HERE / "certificates.json"


def example():
    graph_bits = 4
    log = []
    def query(x):
        bit = markers.oracle(graph_bits, x)
        log.append([x, bit])
        return bit
    returned = markers.learner(query)
    solution = markers.decode(graph_bits, returned)
    return dict(n=markers.N, s=markers.N, epsilon=[1, markers.N],
                edges=graph_bits, clique=list(divmod(solution, 2)), queries=log,
                promise=markers.exact(graph_bits, 2), **{"return": returned})


def canonical(obj):
    return (json.dumps(obj, separators=(",", ":"), sort_keys=True)+"\n").encode("ascii")


def witness(write):
    raw = canonical(example())
    path = independent.WITNESS
    if write:
        # Compress the explicit ordinary tree only after expansion.
        with path.open("wb") as out:
            with gzip.GzipFile(fileobj=out, filename="", mode="wb", mtime=0) as gz:
                gz.write(raw)
    if gzip.decompress(path.read_bytes()) != raw:
        raise ValueError("serialized dialogue or tree differs from the generator")
    return dict(sha256=sha256(raw).hexdigest(), bytes=len(raw), **independent.check())


def run(write=False):
    data = {"example": witness(write)}
    for label, method in [("tensor", tensor.run), ("graph", graph.verify),
                          ("markers", markers.verify), ("buckets", buckets.run),
                          ("pivots", ordered.run), ("pools", pools.run),
                          ("threshold", threshold.run), ("deterministic", deterministic.run),
                          ("scales", scales.run)]:
        print("checking", label, flush=True)
        data[label] = method()
    encoded = (json.dumps(data, sort_keys=True, indent=2)+"\n").encode("ascii")
    if write:
        LEDGER.write_bytes(encoded)
    if LEDGER.read_bytes() != encoded:
        raise ValueError("certificate replay differs")
    print(json.dumps(data["example"], sort_keys=True))
    print("verified", len(data["scales"]), "scale cases and", sha256(encoded).hexdigest())


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="regenerate the example and ledger")
    run(parser.parse_args().write)
