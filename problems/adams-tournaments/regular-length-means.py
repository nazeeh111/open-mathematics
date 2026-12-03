"""Check the signed single-collision trace term without a matrix library."""
from collections import Counter


def product(a,b):
    return [[sum(x*y for x,y in zip(row,col)) for col in zip(*b)] for row in a]


def audit(a,m):
    n = len(a)
    skew = [[a[i][j]-a[j][i] for j in range(n)] for i in range(n)]
    powers = [[[int(i==j) for j in range(n)] for i in range(n)]]
    for _ in range(m):
        powers.append(product(powers[-1],a))
    direct = Counter()
    def visit(word):
        if len(word) <= m:
            for v,step in enumerate(a[word[-1]]):
                if step:
                    visit(word+(v,))
            return
        sign = skew[word[0]][word[-1]]
        direct["all"] += sign
        if len(set(word)) == len(word):
            direct["simple"] += sign
        for j,v in enumerate(word):
            for i in range(j):
                if word[i] == v:
                    direct[j-i] += sign
    for v in range(n):
        visit((v,))
    ka = product(skew,powers[m])
    assert direct["all"] == -sum(ka[i][i] for i in range(n))
    for r in range(1,m+1):
        ka = product(skew,powers[m-r])
        expected = -(m+1-r)*sum(powers[r][i][i]*ka[i][i] for i in range(n))
        assert direct[r] == expected
    return direct["simple"]


if __name__ == "__main__":
    for n,steps in [(7,{1,2,3}),(7,{1,2,4}),(9,{1,2,3,4})]:
        a = [[int((j-i)%n in steps) for j in range(n)] for i in range(n)]
        print(n,sorted(steps),[audit(a,m) for m in range(3,8)])
