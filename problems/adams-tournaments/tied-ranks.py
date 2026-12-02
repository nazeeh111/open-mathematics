"""Reversal change at corresponding chain ranks in cyclic tournament substitutions."""
from math import comb, factorial, gcd, isqrt
from pathlib import Path
from subprocess import run
from sys import argv


def step_sets(q):
    for code in range(1 << (q//2)):
        steps = tuple(d if not (code >> (d-1) & 1) else q-d
                      for d in range(1, q//2 + 1))
        mask = sum(1 << d for d in steps)
        if all(sum(1 << (u*d % q) for d in steps) >= mask
               for u in range(2, q) if gcd(q, u) == 1):
            yield steps


def counts(m):
    full = [sum((-1)**j * comb(k, j) * (k+1-j)**m for j in range(k+1))
            for k in range(m+1)]
    first = [[0]*m]
    for k in range(1, m+1):
        first.append([sum((-1)**(k-1-j) * comb(k-1,j) *
                          (j+1)**r * (j+2)**(m-1-r) for j in range(k))
                      for r in range(m)])
    return full, first


def coefficients(q, m, steps):
    full, _ = counts(m)
    radix = m+1
    place = [radix**j for j in range(q)]
    terms = [[[0]*(m+1) for _ in range(m+1)] for _ in range(q)]
    # Each layer only needs the immediately preceding total number of runs.
    layer = {(1, 0): 1}
    for size in range(1, q*m+1):
        nxt = {}
        for (code, end), ways in layer.items():
            if end:
                k = code % radix
                j = code // place[end] % radix
                weight = 1
                for v in range(1, q):
                    if v != end:
                        weight *= full[code // place[v] % radix]
                terms[end][k][j] += ways * weight
            for d in steps:
                v = (end+d) % q
                if code // place[v] % radix < m:
                    key = code+place[v], v
                    nxt[key] = nxt.get(key, 0)+ways
        layer = nxt
    return terms


def deltas(q, m, steps):
    _, first = counts(m)
    terms = coefficients(q, m, steps)
    # h_first(start,k), h_last(end,j) are pinned at the same rank.
    for d in steps:
        for rank in range(m):
            delta = sum((terms[d][k][j]-terms[q-d][k][j]) *
                        first[k][rank] * first[j][m-1-rank]
                        for k in range(1,m+1) for j in range(1,m+1))-1
            yield d, rank, delta


def primes():
    # Distinct 32-bit primes near the word boundary used by the modular kernel.
    for gap in range(1,1024,2):
        p = 2**32-gap
        if all(p % d for d in range(3,isqrt(p)+1,2)):
            yield p


def modular_deltas(q, m, steps, binary):
    full, first = counts(m)
    cases = [(d, rank) for d in steps for rank in range(m)]
    totals = [0]*len(cases)
    modulus = 1
    # Each endpoint path total is bounded by e (qm-2)!.
    bound = 3*factorial(q*m-2)+1
    size = m+1
    step_mask = sum(1 << d for d in steps)
    for prime in primes():
        if any(f % prime == 0 for f in full):
            continue
        args = [q, m, step_mask, prime]
        for f in full:
            args.extend([f % prime, pow(f, -1, prime)])
        output = run([str(binary)], input=' '.join(map(str,args)), text=True,
                     capture_output=True, check=True)
        table = list(map(int, output.stdout.split()))
        if len(table) != q*size*size:
            raise ValueError('modular coefficient table has wrong size')
        inverse = pow(modulus, -1, prime)
        for index,(d,r) in enumerate(cases):
            x = -1
            for k in range(1,size):
                for j in range(1,size):
                    a = table[(d*size+k)*size+j]
                    b = table[((q-d)*size+k)*size+j]
                    x += (a-b)*first[k][r]*first[j][m-1-r]
            totals[index] += modulus*((x-totals[index])*inverse % prime)
        modulus *= prime
        if modulus > 2*bound:
            break
    if modulus <= 2*bound:
        raise ValueError('not enough moduli for exact recovery')
    for (d,r),x in zip(cases,totals):
        signed = x if 2*x <= modulus else x-modulus
        if abs(signed) > bound:
            raise ValueError('reconstruction outside path-count bound')
        yield d,r,signed


def direct(q, m, steps):
    # Count vertex paths with no block compression.
    n = q*m
    out = [0]*n
    for u in range(n):
        for v in range(n):
            a,r = divmod(u,m)
            b,s = divmod(v,m)
            if (a == b and r < s) or (b-a) % q in steps:
                out[u] |= 1 << v

    result = {}
    for r in range(m):
        totals = [0]*n
        def visit(v, free):
            choices = free & out[v]
            while choices:
                bit = choices & -choices
                choices -= bit
                w = bit.bit_length()-1
                totals[w] += 1
                visit(w,free ^ bit)
        visit(r,((1 << n)-1) ^ (1 << r))
        for d in steps:
            result[d,r] = totals[d*m+r]-1-totals[(q-d)*m+r]
    return result


def sweep(q,m,binary):
    best = None
    cases = 0
    orbits = 0
    for steps in step_sets(q):
        orbits += 1
        values = list(modular_deltas(q,m,steps,binary))
        if q*m <= 15:
            assert values == list(deltas(q,m,steps))
        if q*m <= 12:
            assert {(d,r): x for d,r,x in values} == direct(q,m,steps)
        for d, rank, change in values:
            cases += 1
            if best is None or change > best:
                best = change
            if change >= 0:
                print('nondecreasing', q, m, steps, d, rank, change, flush=True)
    print(q, m, orbits, cases, best, flush=True)


def main():
    binary = Path(__file__).resolve().with_name('tied-ranks.local')
    if argv[1:] == ['sweep']:
        cases = [(3,m) for m in (2,3,5,8,12,20)] + [(5,m) for m in (2,3,4,6,8,10)]
        cases += [(7,m) for m in (2,3,4,5)] + [(9,m) for m in (2,3)] + [(11,2)]
        cases += [(3,32),(5,14),(7,6),(9,4),(11,3),(13,2)]
    else:
        cases = [tuple(map(int, argv[1:]))]
    print('quotient chain_size step_set_orbits arc_comparisons max_delta',flush=True)
    for q,m in cases:
        sweep(q,m,binary)


if __name__ == '__main__':
    main()
