"""Fast independent controls, including a literal letter replay and all short phases."""

import gzip
from functools import cache
import importlib.util
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("word", HERE / "word.py")
word = importlib.util.module_from_spec(spec)
spec.loader.exec_module(word)


def reachable(graph):
    work = [0]
    seen = {0}
    for state in work:
        for child in graph[state]:
            if child not in seen:
                seen.add(child)
                work.append(child)
    return len(work)


def literal(table, runs):
    states = set(range(table["number_of_states"]))
    for count in runs:
        for _ in range(count):
            states = {table["b"][x] for x in states}
        states = {table["a"][x] for x in states}
    return states


def cli(*args):
    return subprocess.run([sys.executable, "-ISBO", HERE/"word.py", *args],
                          capture_output=True, text=True, check=False)


class Controls(unittest.TestCase):
    def test_original(self):
        rows = word.original()
        expected = {1, 277, 305, 505, 509, 511, 10241}
        self.assertEqual(literal(rows, word.WITNESS), expected)
        self.assertEqual(45863, len(word.WITNESS) + sum(word.WITNESS))
        self.assertEqual(json.loads(cli("--table").stdout), rows)
        self.assertEqual(json.loads(cli("--json").stdout)["image"], sorted(expected))
        with tempfile.TemporaryDirectory() as temp:
            path = Path(temp) / "other.gz"
            rows["a"][10] += 1
            path.write_bytes(gzip.compress(json.dumps(rows).encode()))
            with self.assertRaisesRegex(ValueError, "digest"):
                word.original(path)

    def test_every_one_letter_deletion(self):
        # Work backwards from 0, independently of forward exponentiation.
        # A clock rotation acts on two disjoint bitsets and leaves q fixed.
        data = word.original()
        d = 10240
        mask = (1 << d) - 1
        pre = [0] * len(data["a"])
        for x, dest in enumerate(data["a"]):
            pre[dest] |= 1 << x
        used = sum(1 << i for i, v in enumerate(pre) if v)

        @cache
        def starts(runs):
            if not runs:
                return 1
            targets = used & starts(runs[1:])
            sources = 0
            while targets:
                bit = targets & -targets
                sources |= pre[bit.bit_length() - 1]
                targets -= bit
            k = runs[0] % d
            result = sources & 1
            for shift in (1, d+1):
                cycle = (sources >> shift) & mask
                rotated = ((cycle >> k) | (cycle << (d-k))) & mask
                result |= rotated << shift
            return result

        count = 0
        for line in (HERE/"shortest.txt").read_text().splitlines():
            runs = tuple(map(int, line.split()))
            self.assertEqual(starts(runs), 0)
            for i, t in enumerate(runs):
                # Deleting a gate joins its neighbouring clock runs.
                # A trailing clock can be dropped because it fixes the target.
                shorter = runs[:i] if i+1 == len(runs) else runs[:i]+(t+runs[i+1],)+runs[i+2:]
                self.assertTrue(starts(shorter))
                count += 1
                if t:
                    self.assertTrue(starts(runs[:i]+(t-1,)+runs[i+1:]))
                    count += 1
        self.assertEqual(count, 3570)
        # Lemma 10 is conditional on avoidance. This non-avoiding description
        # satisfies the four caps but violates the stronger run bounds.
        self.assertEqual(starts((0, 9152, 9152, 9152, 9152, 9216)).bit_count(), 635)

    def test_failure_trace(self):
        rows = word.original()
        for index, start in ((1, 1), (7, 32)):
            runs = list(word.WITNESS)
            runs[index] -= 1
            bad = cli("--json", *map(str, runs))
            self.assertEqual(bad.returncode, 1)
            self.assertEqual(json.loads(bad.stdout)["failing_start"], start)
            x = start
            for t in runs:
                for _ in range(t):
                    x = rows["b"][x]
                x = rows["a"][x]
            self.assertEqual(x, 0)

    def test_refusals(self):
        for args in [("-1",), ("3.0",), ("1e3",), ("--size", "48"),
                     ("--catalog", "--case", "small"), ("--table", "17")]:
            r = cli(*args)
            self.assertEqual(r.returncode, 2)
            self.assertNotIn("Traceback", r.stderr)
            self.assertEqual(r.stdout, "")
        old = HERE.parent / "resolution" / "checker" / "verify.py"
        result = subprocess.run([sys.executable, "-ISBO", old], capture_output=True, text=True)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("assertions", result.stderr)
        with tempfile.TemporaryDirectory() as tmp:
            for text in ("", "0 123\n", (" ".join(map(str, word.WITNESS)) + "\n") * 2):
                f = Path(tmp) / "bad.txt"
                f.write_text(text)
                with self.assertRaises(ValueError):
                    word.catalog(word.Replay(word.original(), 10240), f)

    def check_instance(self, params):
        m, t, d, k, copies = params
        table = word.construct(*params)
        n = 2*d + 1 + copies
        a, b = table["a"], table["b"]
        self.assertEqual((len(a), len(b)), (n, n))
        edges = list(zip(a, b))
        incoming = [[] for _ in edges]
        for x, pair in enumerate(edges):
            for y in pair:
                self.assertTrue(0 <= y < n)
                incoming[y].append(x)
        self.assertEqual((reachable(edges), reachable(incoming)), (n, n))
        engine = word.Replay(table, d)
        reset = [0] + [t]*(k+1) + [t+1, t, t+1]
        self.assertEqual(set(engine.image(reset)), {0})
        avoid = [0] + [t]*k + [1 << (k-1), t]
        self.assertNotIn(0, engine.image(avoid))
        if n < 5000:
            self.assertEqual(literal(table, reset), {0})
            self.assertEqual(literal(table, avoid), set(engine.image(avoid)))
        if copies:
            # The projection intertwines both letters on *every* state.
            base = word.construct(m, t, d, k)
            project = list(range(2*d+1)) + [1 + j % m for j in range(copies)]
            for name in ("a", "b"):
                self.assertEqual([project[y] for y in table[name]],
                                 [base[name][x] for x in project])
            self.assertEqual(set(engine.image([d])), {a[i] for i in range(2*d+1)})
            if n < 500:
                for runs in ([d], [3*d+1, 0, 2*d], [0, d, 0, d]):
                    self.assertEqual(literal(table, runs), set(engine.image(runs)))

    def test_written_and_smaller(self):
        for key, n, lower in (("written", 4033, 8074), ("small", 2305, 4618)):
            self.check_instance((*word.CASES[key], 4, 0))
            params = json.loads(cli("--case", key, "--parameters").stdout)
            self.assertEqual((params["states"], params["block_lower"]), (n, lower))
            self.assertGreater(lower, 2*n - 2)

    def test_padding_and_parameter_transitions(self):
        for n in (49, 50, 64, 65, 384, 385, 480, 2240, 2241, 2688, 11520, 11521, 13440):
            params = word.family(n)
            m, t, d, k, extra = params
            self.assertEqual(2*d + 1 + extra, n)
            self.assertTrue(0 <= extra < 2*m <= t)
            self.assertEqual(m % (1 << k), 0)
            self.assertGreater(m, ((1 << k)-1)*((1 << k)-2))
            self.check_instance(params)

    def test_read_boundaries(self):
        # Compare block formulas with actual rows, including wrap on short clocks.
        for m, t, d in word.CASES.values():
            a = word.construct(m, t, d)["a"]
            for phase in range(d):
                offset = phase-t
                if a[d+1+phase] != int(offset == 0):
                    self.fail(f"guard at phase {phase}")
                for x in range(m):
                    y = x + offset
                    expected = 1 + y % m
                    if 0 <= y < m:
                        expected = 1 + 2*y % m if y & 8 else 0
                    if a[1+(phase+x) % d] != expected:
                        self.fail(f"m={m}, phase={phase}, x={x}")

    def test_at_most_two_preimages_on_fine_grids(self):
        for m in (8, 16, 32, 128):
            for d in range(1-m, m):
                for grid in (1, 2, 3):
                    total = grid*m
                    count = [0]*total
                    for x in range(total):
                        y = x-grid*d
                        z = (2*y if 0 <= y < total else y) % total
                        count[z] += 1
                    self.assertLessEqual(max(count), 2)


if __name__ == "__main__":
    unittest.main()
