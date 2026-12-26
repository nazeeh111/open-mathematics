#!/usr/bin/env python3
"""Reproduce the two graph tests or independently replay the saved repair lists."""
import argparse
import gzip
from hashlib import sha256
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ORDERS = range(6, 22)
BATCHES = range(64)  # residues for order 21
# OEIS A007021, the portion for orders 6 through 21.
TOTALS = dict(zip(ORDERS, (
    1, 1, 2, 4, 10, 25, 87, 313, 1357, 6244, 30926, 158428, 836749,
    4504607, 24649284, 136610879)))
HEADER = ("n spheres pieces triangles repair3 squares repair4 multi "
          "points direct fallback x16 x17 x18 x19 x20 x21 nodes max "
          "rows_sha256 repairs_sha256").replace(" ", "\t")


def require(ok, detail):
    if not ok:
        raise ValueError(detail)


def digest(file):
    result = sha256()
    with file.open("rb") as f:
        for block in iter(lambda: f.read(1 << 20), b""):
            result.update(block)
    return result.hexdigest()


def summary(folder, n, batch=None):
    name = str(n) if batch is None else f"{batch:02d}"
    def fields(suffix, spec):
        line = (folder / f"{name}.{suffix}").read_text().split()
        words = spec.split()
        require(len(line) == len(words), (n, suffix, line))
        require(all(w == "#" or x == w for x, w in zip(line, words)), (n, suffix, line))
        return [int(x) for x, w in zip(line, words) if w == "#"]

    a, total, maps, roots, direct, fallback = fields(
        "scan", "# spheres # face_tests # points # forests # expand #")
    b, read_f, tri, rt, square, rq, skip_p = fields(
        "open", "# maps # triangles # repair # quadrangles # repair # skipped #")
    c, read_p, skip_f, nodes, largest, *exp = fields(
        "tree", "# points # skipped # nodes # largest # expanded # # # # # #")
    spec = "requests # multiple # unverified 0"
    count, multi = fields("rep", spec)
    require(fields("checked", spec) == [count, multi], "replay discrepancy")
    require(n == a == b == c and total > 0 and (batch is not None or total == TOTALS[n]), "sphere count")
    require(read_f == skip_f == maps and read_p == skip_p == fallback, "handoff count")
    require(roots == direct + fallback and sum(exp) >= fallback, "point coverage")
    require(not any(exp[:max(0, n - 16)]), "expansion below original order")
    require(fallback == (exp[n - 16] if n >= 16 else 0), "default expansions")
    require(rt + rq == count and nodes >= sum(exp), "missing certificate")
    # Count records independently, including the holes and every
    # triangular request implied by each actual rotation.
    rows, cert = folder / f"{name}.rows", folder / f"{name}.cert"
    points = pieces = quads = 0
    with rows.open("rb") as stream:
        for row in stream:
            require(row.endswith(b"\n"), "partial record")
            if row.startswith(b"F "):
                pieces += 1
                rotations = row[2:-1].split(b",")
                require(len(rotations) == n, "map order")
                quads += sum(len(w) == 4 for w in rotations)
            else:
                require(row.startswith(b"P "), "unknown record")
                points += 1
    require((points, pieces) == (fallback, maps), "emitted records")
    require(square == 8 * quads and tri == 3 * ((2*n-4) * maps - 4*quads), "face totals")
    with (folder / f"{name}.options").open("rb") as options, cert.open("rb") as saved:
        for row in saved:
            request = options.readline().split()
            line = row.split()
            require(len(line) > 3 and line[:3] == request[:3], "request correspondence")
            require(set(line[3:]) <= set(request[3:]), "missing original mask")
        require(not options.read(), "missing repair")
    return "\t".join(map(str, (n, total, maps, tri, rt, square, rq, multi, roots, direct,
                                fallback, *exp, nodes, largest, digest(rows), digest(cert))))


def whole(folder, lines):
    """Combine the 64 checked order-21 batches, always in residue order."""
    require(set(lines) == set(BATCHES), "batch index")
    table = [lines[b].split() for b in BATCHES]
    require(all(len(row) == len(HEADER.split()) and int(row[0]) == 21 for row in table),
            "malformed batch summary")
    columns = [21] + [sum(int(row[i]) for row in table) for i in range(1, 18)]
    columns.append(max(int(row[18]) for row in table))
    require(columns[1] == TOTALS[21], "incomplete order 21")
    for ext in ["rows", "cert"]:
        h = sha256()
        for b in BATCHES:
            with (folder / f"{b:02d}.{ext}").open("rb") as f:
                for block in iter(lambda: f.read(1 << 20), b""):
                    h.update(block)
        columns.append(h.hexdigest())
    return "\t".join(map(str, columns))


def references():
    table = (HERE / "census.tsv").read_text().splitlines()
    require(table[0] == HEADER and len(table) == len(TOTALS) + 1, "ledger shape")
    result = {}
    for n, line in zip(ORDERS, table[1:]):
        fields = line.split()
        require(len(fields) == len(HEADER.split()) and int(fields[0]) == n, "order")
        require(int(fields[1]) == TOTALS[n], "plantri total")
        result[n] = line
    return result


def check_repairs(ledger, selected):
    with gzip.open(HERE / "repairs.txt.gz", "rb") as certs:
        for n in ORDERS:
            fields = ledger[n].split()
            count = int(fields[4]) + int(fields[6])
            data = b"".join(certs.readline() for _ in range(count))
            require(sha256(data).hexdigest() == fields[-1], (n, "repair digest"))
            if n in selected:
                result = subprocess.run([sys.executable, "-B", str(HERE / "repair.py")],
                                        input=data, stderr=subprocess.PIPE, check=True)
                want = f"requests {count} multiple {fields[7]} unverified 0\n"
                require(result.stderr.decode() == want, (n, result.stderr))
                print(n, want.strip(), flush=True)
        require(not certs.read(), "surplus certificate")


def run(folder, generator, n, batch=None):
    name = str(n) if batch is None else f"{batch:02d}"
    args = [generator, "-c4", str(n)]
    if batch is not None:
        require(n == 21 and batch in BATCHES, "batch range")
        args.append(f"{batch}/64")
    rows = folder / f"{name}.rows"
    with rows.open("wb") as output, (folder / f"{name}.scan").open("wb") as log:
        with subprocess.Popen(args, stdout=subprocess.PIPE) as source:
            try:
                subprocess.run([str(folder / "scan"), str(n)], stdin=source.stdout,
                               stdout=output, stderr=log, check=True)
            finally:
                source.stdout.close()
            require(source.wait() == 0, "plantri failed")
    with (folder / f"{name}.open").open("wb") as log, rows.open("rb") as stream:
        dest = folder / f"{name}.options"
        pairs = folder / f"{name}.pairs" if n == 21 else dest
        with pairs.open("wb") as out:
            subprocess.run([str(folder / "openings"), str(n)], stdin=stream,
                           stdout=out, stderr=log, check=True)
    if n == 21:
        with pairs.open("rb") as inp, dest.open("wb") as out:
            subprocess.run([sys.executable, "-B", str(HERE / "third.py")], stdin=inp,
                           stdout=out, check=True)
    for flags, source_ext, suffix in [(["--emit"], "options", "rep"), ([], "cert", "checked")]:
        with (folder / f"{name}.{source_ext}").open("rb") as stream:
            with (folder / f"{name}.{suffix}").open("wb") as log:
                result = subprocess.run([sys.executable, "-B", str(HERE / "repair.py"), *flags],
                                        stdin=stream, stderr=log, stdout=subprocess.PIPE)
                require(result.returncode == 0, (folder / f"{name}.{suffix}").read_text())
                if flags:
                    (folder / f"{name}.cert").write_bytes(result.stdout)
    with (folder / f"{name}.tree").open("wb") as log, rows.open("rb") as stream:
        subprocess.run([str(folder / "expand"), str(n), str(folder / "library.txt")],
                       stdin=stream, stderr=log, check=True)
    return summary(folder, n, batch)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--plantri", default="plantri")
    parser.add_argument("--compiler", default="c++")
    parser.add_argument("--orders", type=int, choices=ORDERS, nargs="+", default=list(ORDERS))
    parser.add_argument("--batch", type=int, choices=BATCHES, help="just one order-21 residue")
    parser.add_argument("--repairs", action="store_true", help="replay just the saved lists")
    args = parser.parse_args()
    if args.batch is not None:
        if args.repairs:
            parser.error("use --batch or --repairs separately")
        args.orders = [21]
    ledger = references()
    if args.repairs:
        check_repairs(ledger, args.orders)
        return
    with tempfile.TemporaryDirectory() as out:
        folder = Path(out)
        for tool in ["scan", "openings", "expand"]:
            subprocess.run([args.compiler, "-O3", "-std=c++20", "-Wall", "-Wextra", "-Wpedantic",
                            str(HERE / (tool + ".cpp")), "-o", str(folder / tool)], check=True)
        with (folder / "library.txt").open("wb") as patches:
            for n in range(6, 12):
                subprocess.run([args.plantri, "-c4a", str(n)], stdout=patches, check=True)
        print(HEADER, flush=True)
        for n in args.orders:
            if n == 21:
                expected = (HERE / "batches.tsv").read_text().splitlines()
                require(len(expected) == 65 and expected[0] == "batch\t" + HEADER, "batches file")
                parts = {}
                # Keep names separate from orders 6 through 20.
                out21 = folder / "batches"
                out21.mkdir()
                for tool in ["scan", "openings", "expand", "library.txt"]:
                    (out21 / tool).symlink_to(folder / tool)
                for b in BATCHES if args.batch is None else [args.batch]:
                    parts[b] = run(out21, args.plantri, n, b)
                    require(f"{b}\t{parts[b]}" == expected[b+1], (b, parts[b], expected[b+1]))
                    print("checked batch", b, file=sys.stderr)
                if args.batch is not None:
                    print(parts[args.batch])
                    return
                line = whole(out21, parts)
            else:
                line = run(folder, args.plantri, n)
            require(line == ledger[n], (n, line, ledger[n]))
            print(line, flush=True)


if __name__ == "__main__":
    main()
