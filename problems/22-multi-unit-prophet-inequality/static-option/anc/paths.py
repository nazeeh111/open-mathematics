"""Replay the shared comparator cells for the rational four-draw example."""
from collections import defaultdict
from fractions import Fraction as F
from pathlib import Path
from runpy import run_path

data = run_path(str(Path(__file__).with_name("four.py")))
insist = data["insist"]


def selections(history):
    return history.count("S")


def complete(word):
    insist(len(word) == 4 and selections(word) <= 2, "draw count")
    answer = ""
    for step in word:
        answer += "S" if answer.count("R") == 2 else step
    insist(selections(answer) == 2, "completion")
    return answer


def paths():
    # Enumerate all actual take/pass records, with a virtual pass
    # consuming no observation. Map them to complete paths only at the end.
    words = defaultdict(F)
    masses = defaultdict(F)
    rule = data["ROWS"]
    den = data["D"]

    def visit(history, record, pending, state, weight):
        if weight == 0:
            return
        insist(weight > 0, "negative branch")
        masses[history, pending] += weight
        slots, passes = 2-selections(history), 3-history.count("R")
        if slots == 0:
            words[complete(record + "R"*(4-len(record)))] += weight
            return
        if passes == 0:
            words[complete(record + "S"*(slots-int(pending)))] += weight
            return
        alpha, take = (F(v, den) for v in rule[history])
        skip = (1-alpha)/3
        live = state-skip
        left, right = take/alpha, (live-take)/(1-alpha)
        if pending:
            visit(history+"R", record, False, right, weight*skip/state)
            accept = take/state
            reject = (live-take)/state
        else:
            accept = (alpha-take)/(1-state)
            reject = 1-accept
        visit(history+"S", record+"S", pending, left, weight*accept)
        visit(history+"R", record+"R", pending, right, weight*reject)

    visit("", "", True, F(1), F(99, 100))
    for history in rule:
        alpha = F(rule[history][0], den)
        total = sum(masses[history, j] for j in (True, False))
        insist(total > 0, "missing history")
        for letter, prob in (("S", alpha), ("R", 1-alpha)):
            actual = sum(masses[history+letter, j] for j in (True, False))
            insist(actual == total*prob, "history balance")

    def fixed(record, weight):
        if len(record) == 4:
            words[complete(record)] += weight
        elif selections(record) == 2:
            fixed(record+"R", weight)
        else:
            fixed(record+"S", weight/5)
            fixed(record+"R", weight*4/5)

    fixed("", F(1, 100))
    insist(len(words) == 6 and sum(words.values()) == 1, "word distribution")
    return words


def rank(word, letter, i):
    return [j for j, a in enumerate(word) if a == letter][i-1]


def coordinate(words, i, j):
    return sum(p for w, p in words.items() if rank(w, "S", i) < rank(w, "R", j))


def direct_charge(words, p, q):
    ans = 2*q
    for letter, rate in (("S", 1-q), ("R", q)):
        for j in (1, 2):
            ans += rate*sum(v for w, v in words.items() if rank(w, letter, j) < rank(p, letter, j))
    return ans


def main():
    words = paths()
    cells = [(i, j) for i in (1, 2) for j in (1, 2)]
    coords = {(i, j): coordinate(words, i, j) for i, j in cells}
    q0, q1, q2 = data["LEVELS"]
    a, b, c = data["HEIGHTS"]
    values = [0, c, c+b, c+b+a]
    probs = [1-q2, q2-q1, q1-q0, q0]
    V = [[F(0)]*3]
    for _ in range(4):
        old = V[-1]
        V.append([F(0)] + [sum(p*max(old[j], x+old[j-1]) for x, p in zip(values, probs))
                            for j in (1, 2)])
    prices = {(i, j): V[5-i-j][3-i] - V[5-i-j][2-i] for i, j in cells}

    def comparator(z):
        selected = [i+sum(prices[i, j] >= z for j in (1, 2)) for i in (1, 2)]
        return "".join("S" if i in selected else "R" for i in range(1, 5))

    mu = V[1][1]
    mid = comparator(mu)
    cuts = sorted(set(values + list(prices.values())))
    signs = defaultdict(F)
    total = F(0)
    blocks = data["rows"]()
    tally = 0
    for low, high in zip(cuts, cuts[1:]):
        z, width = (low+high)/2, high-low
        q = sum(p for v, p in zip(values, probs) if v > z)
        path = comparator(z)
        branch = path[-1]
        insist((branch == "S") == (z <= mu), "last edge")
        charge = 2*q
        for i, step in enumerate(path, 1):
            j = selections(path[:i])
            cut = selections(mid[:i])
            insist(j <= cut if branch == "S" else j >= cut, "separator")
            cell = j, i-j
            if cell in coords:
                err = int(step == "S") - q
                signs[branch, cell] += width*err
                if step == "R":
                    charge += q
        total += charge*width
        affine = charge
        for i, step in enumerate(path, 1):
            j = selections(path[:i])
            cell = j, i-j
            if cell in coords:
                affine += coords[cell]*(int(step == "S")-q)
        insist(affine == direct_charge(words, path, q), "two cut formulas")
        reward = F(99, 100)*data["base"](blocks, q)[0]+data["static"](q, F(1, 5))/100
        insist(F("0.90036")*data["prophet"](q) <= reward <= affine, "coverage and cut")
        tally += 1
    P = data["benchmark"]()
    insist(total == V[4][2] and total > F("0.900409")*P, "Bellman objective")
    insist(mid == "SRRS" and tally == 7, "separator or interval count")
    insist(signs["S", (1, 1)] == q0*(V[2][1]-mu) > 0, "missing shared residual")
    insist(F("0.980798")*P < total < F("0.980799")*P, "Bellman bracket")
    print("Six complete words, separator", mid, "and", tally, "height intervals.")
    for cell in cells:
        d = signs["S", cell]
        insist(d >= 0 and d == -signs["R", cell], "residuals")
        if d:
            insist(selections(mid[:sum(cell)]) == cell[0], "shared vertex")
        print(cell, "selection residual", d)
    print("Bellman ratio in millionths", (10**6*total)//P, -((-10**6*total)//P))


if __name__ == "__main__":
    main()
