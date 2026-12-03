"""Generate the factor-affine bases and certify every surviving second selector."""

import gzip
import json
import sys
from argparse import ArgumentParser
from collections import Counter
from hashlib import sha256
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from even_factors import factors_squarefree
from fold_signs import character_solve, sign_equations
from golay_support import product, remainder, star
from search4p import recover, verify
from search116 import parity_space, regular_masks
from signs_mod8 import classify


def factor_bases(repeating=False):
    initial = (1 | (((1 << 40) - 1) << 41)) if repeating else (1 | (1 << 81))
    directions = [(1 << j) | (1 << (81 - j)) for j in range(1, 41)]
    factors = factors_squarefree((1 << 41) - 1)
    assert len(factors) == 2 and product(*factors) == (1 << 41) - 1
    for f in factors:
        columns = [remainder(d if repeating else d ^ (d << 1), f) for d in directions]
        target = remainder(
            initial if repeating else (initial ^ (initial << 1)) ^ (1 << 82), f
        )
        pivots = {}
        free = []
        for i, v in enumerate(columns):
            row = 1 << i
            while v and v.bit_length() in pivots:
                w, label = pivots[v.bit_length()]
                v ^= w
                row ^= label
            if v:
                pivots[v.bit_length()] = v, row
            else:
                free.append(row)
        origin = 0
        while target:
            w, label = pivots[target.bit_length()]
            target ^= w
            origin ^= label

        def translate(label):
            bits = 0
            while label:
                k = (label & -label).bit_length() - 1
                bits ^= directions[k]
                label &= label - 1
            return bits

        basis = [initial ^ translate(origin), *(translate(v) for v in free)]
        assert len(basis) == 31
        yield basis


def parity_certificate(s, t):
    # Independently record a combination of ordinary same-color lag equations.
    pivot = {}
    u, v = s & ~t, s & t
    for lag in range(1, 164):
        starts = (u & (u >> lag)) | (v & (v >> lag))
        assert not starts.bit_count() % 2
        inc = starts ^ (starts << lag)
        rhs = (starts.bit_count() // 2) & 1
        labels = 1 << lag
        while inc:
            col = (inc & -inc).bit_length() - 1
            if col not in pivot:
                pivot[col] = inc, rhs, labels
                break
            old, bit, row = pivot[col]
            inc ^= old
            rhs ^= bit
            labels ^= row
        else:
            if rhs:
                incidences, edges = 0, 0
                for d in range(1, 164):
                    if labels >> d & 1:
                        for j in range(164 - d):
                            if (
                                s >> j & 1
                                and s >> (j + d) & 1
                                and not ((t >> j) ^ (t >> (j + d))) & 1
                            ):
                                incidences ^= (1 << j) | (1 << (j + d))
                                edges += 1
                assert incidences == 0 and edges % 4 == 2
                return labels
    raise ValueError("no first-parity contradiction")


def audit(masks, repeating=False, record=None):
    regular = regular_masks(164)
    j = (1 << 164) - 1
    cases = Counter()
    expected_high = None
    if repeating:
        path = HERE / "high_repeating.full.sign-certificates.json.gz"
        expected_high = {
            (int(s, 16), int(t, 16)) for s, t, _ in json.loads(gzip.decompress(path.read_bytes()))
        }
    covered_high = set()
    exceptional = []
    witness_hash = sha256()
    for b in sorted(masks):
        assert b & 1 and star(b, 82) == ((((1 << 82) - 1) ^ b) if repeating else b)
        s = b | ((b if repeating else (((1 << 82) - 1) ^ b)) << 82)
        if s in regular:
            cases["regular_first"] += 1
            continue
        if repeating:
            # Match the independent f^2, fg, g^2 search for this subbranch.
            f, g = 0x1B4E5B, 0x17CE7D
            high = any(
                not remainder(b, divisor)
                for divisor in (product(f, f), product(f, g), product(g, g))
            )
        result = parity_space(s, 164)
        assert result is not None
        u, generators = result
        for k in range(1 << len(generators)):
            if k:
                u ^= generators[(k & -k).bit_length() - 1]
            t = (s ^ u) | star(u, 164)
            assert t & 1 and product(s, t) == product(j, s & t)
            if repeating and t == (1 << 82) - 1:
                cases["default_second_in_retained"] += 1
                continue
            if t in regular:
                cases["regular_second"] += 1
                continue
            if repeating and high:
                covered_high.add((s, t))
            status, detail = classify(164, s, t, 12)
            if status == "unknown":
                witness = character_solve(sign_equations(164, s & ~t, s & t))
                status, detail = (
                    ("exact_character", None) if witness is None else ("signs", witness)
                )
            if status == "signs":
                sparse = [
                    [
                        (1 - 2 * ((detail >> j) & 1)) if part >> j & 1 else 0
                        for j in range(164)
                    ]
                    for part in (s & ~t, s & t)
                ]
                rows = recover(sparse)
                verify(rows)
                raise RuntimeError(f"verified binary pair: {rows}")
            cases[status] += 1
            if status == "parity":
                labels = parity_certificate(s, t)
                certificate = f"{s:x} {t:x} {labels:x}\n".encode()
                witness_hash.update(certificate)
                if record is not None:
                    record(certificate)
            elif status in ("mod8", "exact", "exact_character"):
                if character_solve(sign_equations(164, s & ~t, s & t)) is not None:
                    raise ValueError("independent character solver found signs")
                exceptional.append(
                    {
                        "s": hex(s),
                        "t": hex(t),
                        "method": status,
                        "parameter": detail,
                        "exact_character_solution": None,
                    }
                )
            else:
                raise ValueError((hex(s), hex(t), status, detail))
    result = {
        "first_selectors": len(masks),
        "counts": dict(sorted(cases.items())),
        "parity_certificate_sha256": witness_hash.hexdigest(),
    }
    if exceptional:
        result["independent_character_cases"] = exceptional
    if repeating:
        if covered_high != expected_high:
            raise AssertionError("high-valuation partner sets disagree")
        result["independent_high_valuation_ordered_pairs"] = len(covered_high)
    return result


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("--bases", action="store_true")
    cli.add_argument("--repeating", action="store_true")
    cli.add_argument("mask_file", nargs="?", type=Path)
    args = cli.parse_args()
    if args.bases:
        for basis in factor_bases(args.repeating):
            print(" ".join(format(v, "x") for v in basis))
    else:
        if not args.mask_file:
            cli.error("supply a list of hex first-half masks or --bases")
        text = (
            gzip.decompress(args.mask_file.read_bytes()).decode()
            if args.mask_file.suffix == ".gz"
            else args.mask_file.read_text()
        )
        rows = [int(s, 16) for s in text.splitlines()]
        assert len(rows) == len(set(rows))
        print(json.dumps(audit(rows, args.repeating), sort_keys=True))
