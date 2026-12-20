"""Exact checks for the strengthened explanation and leading tree bounds."""
from fractions import Fraction as F
from itertools import combinations
from math import comb
import json
from walk import coeff, require


def pin_test():
    t, mask = 28, 2
    n = 2*t+mask
    terms = [(frozenset(range(i, i+t)), {i}) for i in (0, t)]
    positive = [s - neg for s, neg in terms]
    full = {frozenset({n-1-i}) for i in range(mask)}
    for (s, neg), p in zip(terms, positive):
        require(8*len(p) >= 7*t)
        for j in range(len(neg)+1):
            for sub in combinations(neg, j):
                full.symmetric_difference_update({p | frozenset(sub)})
    top = [s for s in full if len(s) == t]
    recovered = [(s, {i for i in s if (s-{i}) in full}) for s in top]
    require(all(row in recovered for row in terms))
    require({next(iter(s)) for s in full if len(s) == 1} == {n-2, n-1})

    # Unary bit length followed by a separator and the bits. Raw term
    # lengths are fixed by t. Index values range from 1 to n.
    prefix = lambda k: 2*k.bit_length()+1
    B = sum(map(prefix, (n, t, mask, len(terms), len(full))))
    B += t*len(terms)*(1+n.bit_length())
    B += sum(prefix(len(s))+len(s)*n.bit_length() for s in full)
    b, lam = (B+1).bit_length(), (n+t-1)//t
    # 1/ln(2) > 10/7, using ln(2)=sum 2^-i/i and its geometric tail.
    ln2_upper = sum(F(1, (2**i)*i) for i in range(1, 17)) + F(1, 2**16)
    require(ln2_upper < F(7, 10))
    require(t < b*lam and b*lam*ln2_upper < t)
    require((t+1)**2 < 2**(t//2))

    def score(live, k):
        return sum((n-len(s))**k for s in live)

    remaining, chosen = positive, set()
    initial = score(remaining, t-2)
    require(initial < n**(t-2))
    for left in reversed(range(t-2)):
        options = [[s for s in remaining if i not in s] for i in range(n)]
        scores = [score(v, left) for v in options]
        require(sum(scores) == score(remaining, left+1))
        i = scores.index(min(scores))
        if i < n-mask:
            chosen.add(i)
        remaining = options[i]
        if not remaining:
            break
    require(not remaining and len(chosen) <= t-2)
    require(all(chosen & s for s in positive))
    return {"n": n, "degree": t, "b": b, "lambda": lam, "A": str(F(b*lam, t)),
            "B": B, "pins": sorted(chosen), "maximum_witness_degree": len(chosen)+1,
            "initial_sum": initial, "total_sequences": n**(t-2)}


def leakage():
    # M disjoint signed terms with one negative each. On each step the
    # coordinate with largest weight decrease is positive in a live term.
    t, M = 128, 176
    n = t*M+2
    weights = M
    for i in range(t-2):
        unpinned = n-2-i
        positives = (t-1)*weights
        negatives = weights
        unused = unpinned - positives - negatives
        require(unused >= 0)
        mean = F(positives*(weights-1)+negatives*(weights+1)+unused*weights, unpinned)
        require(weights-1 <= mean <= weights*(1-F(t-2, n)))
        weights -= 1
    require(0 < weights <= M*(1-F(t-2, n))**(t-2))
    # Product formula for the parity of independent surviving terms.
    conditional = (1-(1-F(2, 2**t))**weights)/2
    require(0 < conditional < F(weights, 2**t))
    return {"width": t, "terms": M, "remaining": weights, "chosen_degree": t-1,
            "conditional_upper_denominator": 2**t, "conditional_upper_numerator": weights}


def leading():
    # Dyadic gamma and rational approximations from above. Verify the
    # exact algebra before the fair-coin bound at both large and small A.
    count = 0
    for j in range(2, 18):
        g = F(1, 2**j)
        q = 8/g
        alpha, small, A = g**4, g**3, g**(-4)
        l = sum(F(1, (2**i)*i) for i in range(1, j+4)) + F(1, 2**(j+3))
        require(l <= F(7, 10)+g/4)
        t = 2**(3*j)
        d = 2*(l+g)*A*t/(1-g)
        D = -(-d.numerator//d.denominator)
        require(D <= 4*A*t and D / F(2) - l*A*t/(1-g) >= g*A*t)
        require(2*(g*A*t)**2 >= D*8*t)
        require(q*(g-small)-comb(int(q), 2)*alpha-q*small >= 5)
        count += 1
    return count


def sharp_miss():
    # Sparse relaxation, unbalanced mask. H=x9 V, V=x10 ... x18.
    table = []
    leaked = []
    S = 255
    for x in range(1 << 18):
        ones, bit, tail = x & S, (x >> 8) & 1, (x >> 9) == 511
        y = bool(bit and ones == S) ^ tail
        gate = int((ones == S) if bit and tail else (ones == 0))
        if gate and y:
            leaked.append(x)
        table.append(gate)
    full = coeff(table, 2)
    require(leaked == [511 << 9])
    require(S in full and not any(v != S and v & S == S for v in full))
    require(max(s.bit_count() for s in full) > 9)
    return {"width": 9, "raw_support": S, "monomials": len(full),
            "max_total_degree": max(s.bit_count() for s in full),
            "leaking_assignments": leaked}


if __name__ == "__main__":
    print(json.dumps({"pin": pin_test(), "leakage": leakage(),
                      "dyadic_cutoffs": leading(), "one_miss": sharp_miss()},
                     sort_keys=True, indent=2))
