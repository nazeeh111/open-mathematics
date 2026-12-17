"""Check the variable-length allocation using integral mass units.

No floating point logs or sampling are used. The count sweep and the
explicit assignments take separate routes through the carry calculation.
"""
from hashlib import sha256

from exhaust import check, save


def clog(num, den=1):
    """Ceiling of the binary logarithm for a ratio >= 1."""
    check(num >= den and den > 0)
    return ((num-1)//den).bit_length()


def params(d, n):
    length = clog(d**4)
    level = clog(n, d)
    lnum = clog(n**level, d**level)
    goal = (((d-2)*level-lnum-1) << length)//(n*level)
    quota = 2*goal
    start = length+1-quota.bit_length()
    check(1 <= start < length)
    check(goal*n*level >= ((d-2)*level-lnum-2) << length)
    return length, start, quota


def pivot(length, start, quota):
    # Split just before the first zero digit. No split when all digits are one.
    for j in range(start+1, length+1):
        if not (quota >> (length-j)) & 1:
            return j-1
    return length+1


def counts(d, n, m, *, first=False):
    length, start, quota = params(d, n)
    check(m >= 16*d, "first level must have eight D distinct items")
    p = start if first else pivot(length, start, quota)
    rem = used = 0
    result = []
    for j in range(start, length+1):
        units = m*((quota >> (length-j)) & 1)
        if j >= p:
            units += 8*d*(-1 if j == p else 2 if j == length else 1)
        total = units+2*rem
        cap = d-j-1
        check(cap >= d//2 and cap//2 > length)
        number, rem = divmod(total, cap)
        if j == length and rem:
            number += 1
        check(number >= 8)
        result.append((number, rem))
        used += number << (length-j)
    return result, (1 << length)-used


def assigned(d, n, m):
    length, start, quota = params(d, n)
    expected, space = counts(d, n, m)
    check(space > 0)
    p = pivot(length, start, quota)
    block = 8*d
    earned = [0]*m
    carry = set()
    offset = words = entries = 0
    smallest = d
    digest = sha256()
    for j in range(start, length+1):
        # Equal items occur consecutively. The first occurrence of each
        # of the first residue distinct items moves to the next level.
        digit = (quota >> (length-j)) & 1
        base = 1 << (length-j)
        cap = d-j-1
        mult = [digit+2*(i in carry) for i in range(m)]
        if j == p:
            for i in range(block):
                mult[i] -= 1
        elif j > p:
            for i in range(block):
                mult[i] += 1+(j == length)
        check(min(mult) >= 0 and max(mult) <= 5)
        number, rem = divmod(sum(mult), cap)
        if j == length and rem:
            number += 1
        check((number, rem) == expected[j-start])
        carry = set()
        buckets = [[] for _ in range(number)]
        take = 0 if j == length else rem
        t = 0
        for i, c in enumerate(mult):
            if take and c:
                take -= 1
                carry.add(i)
                c -= 1
            for _ in range(c):
                buckets[t % number].append(i)
                t += 1
        check(take == 0)
        for ids in buckets:
            check(offset % base == 0 and offset+base < 1 << length)
            label = offset//base
            digest.update(f"{j}:{label}:{len(ids)};".encode())
            offset += base
            # Interval starts at the previous endpoint. Distinct binary
            # words are prefix free exactly when their intervals are disjoint.
            check(length < len(ids) <= cap)
            check(len(set(ids)) == len(ids), "duplicate item at one word")
            # Label the last R items as the opposite address bank.
            check(any(i < m-length for i in ids), "word with no ordinary variable")
            for i in ids:
                earned[i] += base
            entries += len(ids)
            words += 1
            smallest = min(smallest, len(ids))
    check(not carry and offset+space == 1 << length)
    check(min(earned) == max(earned) == quota)
    check((1 << length)-1 >= quota, "switch influence")
    return dict(depth=d, n=n, items=m, last=length, start=start, quota=quota,
                words=words, smallest_set=smallest, entries=entries,
                free_words=space, intervals_sha256=digest.hexdigest())


def survey():
    # Curves at and adjacent to exact powers of two, plus interior ratios.
    checked = 0
    worst = None
    for d in (128, 171, 256, 300, 511, 512, 513, 1024, 4096, 16384, 65536, 10**6):
        for h in sorted({39, 47, 63, 64, 65, 90, 127, 128, 161, 256,
                         500, 512, 999, 2048, 8192, d}):
            for n in (d*h-1, d*h, d*h+1, d*h+d//3):
                if not 34*d <= n <= d*d:
                    continue
                for m in sorted({(n-1)//2, n//2}):
                    _, space = counts(d, n, m)
                    check(space > 0, f"no unused word at {d}, {n}, {m}")
                    r = clog(d**4)
                    if worst is None or space*worst[1] < (1 << r)*worst[0]:
                        worst = space, 1 << r, d, n
                    checked += 1
    return dict(cases=checked, min_unused=worst)


if __name__ == "__main__":
    cases = [(128, 4875), (171, 10772), (171, 171*64), (256, 256*127+1),
             (300, 300*63-1), (512, 512*40), (512, 512*137)]
    d, n, m = 171, 10772, 5386
    old = counts(d, n, m, first=True)[1]
    new = counts(d, n, m)[1]
    check(old == -94020 and new > 0, "stress case for early splitting")
    fixture = dict(d=d, n=n, m=m, first=old, delayed=new)
    print("unused words", fixture)
    data = dict(regression=fixture, survey=survey(), assignments=[assigned(d, n, m)
                for d, n in cases for m in sorted({(n-1)//2, n//2})])
    print(data["survey"], sum(x["words"] for x in data["assignments"]), "words")
    save(__file__, data)
