"""Construct the four-choice comparison functions with integer arithmetic."""
from functools import lru_cache

K, B, H = 4, 120, 16
I = 6*H
D = 3*10**11
G = 10**6


def require(test, message):
    if not test:
        raise ArithmeticError(message)


def first(predicate):
    # Locate a feasible increment by doubling and bisection. Only the
    # final inequalities are required. Optimality of an increment and
    # monotonicity of the search predicate play no part in verification.
    a, b = -1, 1
    while not predicate(b):
        a, b = b, 2*b
        if b >= 2**48:
            raise ArithmeticError('no admissible increment')
    while b-a > 1:
        c = (a+b)//2
        if predicate(c):
            b = c
        else:
            a = c
    return b


@lru_cache(None)
def jump(r):
    if r == 0:
        return 0, G

    def fails(s):
        return r*(256*G+s)**128 > B*H*(256*G-s)**128

    z = first(fails)-1
    require(0 <= z < 256*G and not fails(z), 'logarithm')
    g = G - (r*(G+z))//(B*H)
    require(0 <= g <= G, 'bounding jump')
    return z, g


def node(t, j, i):
    return max(0, H*t - max(0, (K+1-j)*H-max(i-1, 0)))


def get(v, j, i):
    if j == 0:
        return 0
    return v[j][min(i, I)]+(D//H)*max(0, i-I)


def displacement(v, j, i, g):
    s, t = divmod((G-g)*H, G)
    return (G-t)*get(v, j-1, i+s) + t*get(v, j-1, i+s+1)


def enough(q, p):
    w = max(0, q)
    return 17*D*G*w+32*w*w <= 4*B*D*G*G*p


def next_grid(u, t):
    v = [[0]*(I+1) for _ in range(K+1)]
    for j in range(1, K+1):
        for i in range(I, -1, -1):
            _, g = jump(node(t, j, i))
            a = u[j][i]
            q0 = displacement(u,j,i,g)-G*a + g*H*(get(u,j,i+1)-a)
            q1 = displacement(v,j,i,g)-G*a
            head = get(v, j, i+1)-a

            def upper(p):
                rise = D//H if i == I else head-p
                return enough(max(q1+g*H*rise, G*(get(v,j-1,i+H)-a)), p)

            def lower(p):
                return enough(max(q0, G*(get(u,j-1,i+H)-a))+G*p, p)

            lb = 0
            if i < I:
                lb = max(lb, 2*get(v,j,i+1)-get(v,j,i+2)-a)
            p = max(lb, first(upper), first(lower))
            require(upper(p) and lower(p), 'bin endpoint')
            v[j][i] = a+p
    return v


def grids():
    u = [[0]*(I+1)] + [
        [max(0, D//H*i-(K-j)*D-5*j*(D//16)) for i in range(I+1)] for j in range(1,K+1)]
    yield u
    for t in range(B):
        u = next_grid(u,t)
        yield u


def inspect():
    count = last = 0
    for t, v in enumerate(grids()):
        if t and v != previous:
            last = t
        for j in range(1,K+1):
            for i in range(I+1):
                a = get(v,j,i)
                require(a+get(v,j,i+2) >= 2*get(v,j,i+1), 'convexity')
                if t == 0:
                    require(16*(a+(K-j)*D)+5*j*D >= 16*(D//H)*i, 'terminal')
                    continue
                u = previous
                _, g = jump(node(t-1,j,i))
                p = a-u[j][i]
                require(p >= 0, 'time')
                for w in [u, v]:
                    residual = (displacement(w,j,i,g) + H*g*get(w,j,i+1)
                                + G*p - (G+H*g)*w[j][i])
                    require(enough(residual, p), 'derivative comparison')
                    require(enough(G*(get(w,j-1,i+H)-w[j][i]+p), p), 'zero displacement')
                    count += 2
        previous = v
    require(1000*get(v,K,0) <= 187*D, 'initial cost')
    print('Time intervals', t, 'last nonzero change', last)
    print('Space intervals per slot', I)
    print('Endpoint tests', count)
    print('Initial cost', get(v,K,0), '/', D)


if __name__ == '__main__':
    inspect()
