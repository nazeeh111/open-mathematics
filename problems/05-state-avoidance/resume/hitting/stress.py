"""Try to falsify universal sufficiency of the hitting-set dimension test."""
from collections import deque
from random import Random
from check import image, test


def distance(n, letters):
    q = deque([(1, 0)])
    seen = {1}
    while q:
        mask, depth = q.popleft()
        for a in letters:
            nxt = sum(1 << i for i, y in enumerate(a) if mask & (1 << y))
            if not nxt:
                return depth + 1
            if nxt not in seen:
                seen.add(nxt)
                q.append((nxt, depth + 1))


def reset_distance(n, letters):
    start = (1 << n) - 1
    q = deque([(start, 0)])
    seen = {start}
    while q:
        s, d = q.popleft()
        if s.bit_count() == 1:
            return d
        for a in letters:
            t = image(s, a)
            if t not in seen:
                seen.add(t)
                q.append((t, d + 1))


def run():
    rng = Random(20261129)
    for n in (7, 8, 9, 10):
        tested = 0
        for _ in range(12000):
            b = [0, *range(2, n), 1]
            a = [0, *range(n)]
            a.remove(rng.randrange(1, n))
            rng.shuffle(a)
            if a[0] == 0:
                continue
            ds = distance(n, [a, b])
            if ds is None or ds <= n:
                continue
            rt = reset_distance(n, [a,b])
            if rt is None:
                continue
            tested += 1
            result = test([a, b], 0)[1]
            if result is None:
                print('failure', n, 'target distance', ds, 'reset distance', rt,
                      'a', a, 'b', b)
                return
            if tested >= 50:
                break
        print(n, 'qualified hard targets checked', tested, flush=True)


if __name__ == '__main__':
    run()
