"""Integer brackets for the first nine boundary parameters."""
from fractions import Fraction as Q

D = 10**6


def path(n, a, up):
    x = 0
    path = []
    for _ in range(n):
        u = n*D*x**(n-1)+a*D**(n-1)
        l, h = 0, 2*D
        while h-l > 1:
            c = (l+h)//2
            if (n-1)*c**n <= u:
                l = c
            else:
                h = c
        x = h if up else l
        path.append(x)
    return path


def records(n):
    out = []
    for upper in [False, True]:
        l, h = 0, D//100
        while h-l > 1:
            c = (l+h)//2
            if path(n, 100*c, not upper)[-1] < D+(not upper):
                l = c
            else:
                h = c
        a = (h if upper else l)*100
        w = path(n, a, not upper)
        assert (w[-1]>=D if upper else w[-1]<=D)
        w[-1] = D
        out.append((a, w))
    return out


def run():
    prev = Q(1)
    for n in range(2, 11):
        (a, x), (b, y) = records(n)
        high, low = Q(D, D+a), Q(D, D+b)
        assert (n-1)**2*(prev-high)>Q(1,100)
        print(n, a, b, *x[:-1], '/', *y[:-1], (10**5*(prev-high)).__floor__())
        prev = low


if __name__ == '__main__':
    run()
