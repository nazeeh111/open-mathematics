"""Exhaustive checks of the two finite clause arguments in four-sides.tex."""

from itertools import product


def check_monotone():
    # The inputs are left-old, right-old, left-new, right-new.
    choices = list(product((0, 1), repeat=4))
    tables = 0
    failures = 0
    for active in choices:
        legal = [
            s
            for s in choices
            if all(s[i] <= active[i] for i in range(4))
            and all(
                not (active[i] and active[i + 2]) or s[i] <= s[i + 2] for i in (0, 1)
            )
        ]

        # Enumerate all 6 increasing Boolean functions of two inputs. Substituting
        # zero at inactive inputs leaves constants and the one-input cases too.
        def evaluate(op, x, y):
            return (0, 1, x, y, x and y, x or y)[op]

        for f, g in product(range(6), repeat=2):
            tables += 1

            def failed(s, f=f, g=g):
                return evaluate(f, *s[:2]) and not evaluate(g, *s[2:])

            safe = [s for s in legal if not failed(s)]
            for s in legal:
                if not failed(s):
                    continue
                failures += 1
                pins = {}
                for i in (0, 1):
                    j = i + 2
                    if not (active[i] or active[j]):
                        continue
                    if active[i] and (not active[j] or s[i]):
                        pins[i] = s[i]
                    else:
                        pins[j] = s[j]
                assert len(pins) <= 2
                assert all(any(t[i] != bit for i, bit in pins.items()) for t in safe)
    print(
        "Order-respecting pin tests", tables, "function pairs and", failures, "failures"
    )


def check_product():
    n = 0
    for u, v, c in product((0, 1), (0, 1), (0, 1, 2)):
        for lam, rho, delta, theta in product((0, 1), repeat=4):
            x = delta + theta - u
            y = lam + rho - v
            if x not in (0, 1) or y not in (0, 1):
                continue
            n += 1
            pairwise = (
                c <= lam + delta
                and lam + u <= c + theta
                and delta + v <= c + rho
                and theta + rho + c <= u + v + 1
            )
            assert pairwise == (x * y == lam + delta - c)
    print("Product test", n, "tuples with binary factors")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    check_monotone()
    check_product()
