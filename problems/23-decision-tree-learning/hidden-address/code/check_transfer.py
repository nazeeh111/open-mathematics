"""End-to-end tests, including unreachable leaves at repeated tests."""
import json
from check_nested import monotone_tables, verify_tree
from example import example
from repair_learner import try_table
from transfer import transfer, primes, fresh, dual, cheapest


def terminal(limit):
    def run(free, ask, _s):
        tree = try_table(ask, free, limit)
        if tree is None or type(tree) is bool:
            return tree
        # Preserve all feasible labels but inject two impossible leaves.
        i, lo, hi = tree
        return i, (i, lo, True), (i, False, hi)
    return run


def check_repeat():
    # x AND y, with a high answer at x=0 followed by x=1.
    repeated = (1, (1, False, True), (2, False, True))
    assert primes(repeated) == [1]
    assert primes(fresh(repeated, 3)) == [3]
    assert primes(fresh(dual(repeated), 3)) == [1, 2]
    assert cheapest(3, lambda x: x == 3) == (1, False, (2, False, True))
    return True


def main():
    answer = {"repeated": check_repeat()}
    counts = dict(tables=0, labels=0)
    for n in range(5):
        for v in monotone_tables(n):
            # Deliberately request the single terminal class of all n-juntas.
            t = transfer(n, 0, 1 << n, v.__getitem__, terminal(n))
            counts["labels"] += verify_tree(t, n, n, v.__getitem__)["words"]
            counts["tables"] += 1
    answer["census"] = counts

    def majority(word):
        return (word & 7).bit_count() >= 2

    def positive(word):
        return majority(word) and (word & 120).bit_count() >= 2

    def negative(word):
        return majority(word) or (word & 120).bit_count() >= 2

    for name, n, k, l, oracle in (
        ("and", 7, 3, 4, positive),
        ("or", 7, 3, 4, negative),
        ("selector", 12, 5, 3, example),
    ):
        result = {}
        t = transfer(n, k, 1 << (k+l), oracle, terminal(l), result)
        answer[name] = {**verify_tree(t, n, n, oracle), **result}
        assert result['merges']
    assert answer["selector"]["trials"] > 0
    return answer


if __name__ == '__main__':
    print(json.dumps(main(), sort_keys=True, indent=2))
