"""Check the near-interval witnesses in increasing index order."""

PAIRS = [
    ("+++-", "+-++"),
    ("--++-+-+--", "--+++++-++"),
    ("---++---+-++-+-+-++--+----", "---++---+-+++++-+--++-++++"),
]


def check(left, right):
    if len(left) != len(right) or len(left) % 2 or set(left + right) - {"+", "-"}:
        raise ValueError("expected equal even-length binary rows")
    x, y = ([1 if ch == "+" else -1 for ch in row] for row in (left, right))
    n = len(x)
    p = n // 2
    agreement = {i for i in range(n) if x[i] == y[i]}
    if agreement != set(range(p - 1)) | {p}:
        raise ValueError("incorrect agreement set")
    for k in range(1, n):
        if sum(x[i]*x[i+k] + y[i]*y[i+k] for i in range(n-k)):
            raise ValueError(f"nonzero correlation at lag {k}")
    return n


if __name__ == "__main__":
    for pair in PAIRS:
        print(f"Length {check(*pair)} verified")
