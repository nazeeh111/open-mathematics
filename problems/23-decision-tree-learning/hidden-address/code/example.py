"""The twelve-bit example. The wiring is private to this oracle."""


def example(x):
    # Five controls a,b,c,r,s. Seven data bits x1,...,x7.
    a, b, c, r, s = (bool(x & (1 << j)) for j in range(5))
    count = a + b + c
    if count != 1:
        return count >= 2
    if (c and r) or ((a or b) and s):
        return True
    start = 5 if a else (7 if b else 9)
    return ((x >> start) & 7).bit_count() >= 2
