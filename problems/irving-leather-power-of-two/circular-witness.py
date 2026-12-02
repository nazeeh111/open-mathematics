"""One-shore circular preferences realizing the Fibonacci number F_(n+1)."""
import argparse
from itertools import permutations


def construct(n):
    circle = list(range(0,n,2)) + list(reversed(range(1,n,2)))
    men = [circle[circle.index(i):] + circle[:circle.index(i)] for i in range(n)]
    p = list(range(n))
    visits = [[w] for w in p]
    for parity in (0,1):
        for i in range(parity,n-1,2):
            j=i+1
            visits[p[i]].append(j)
            visits[p[j]].append(i)
            p[i],p[j]=p[j],p[i]
    women = [v[::-1] + [i for i in range(n) if i not in v] for v in visits]
    return men,women


def fibonacci(k):
    a,b=0,1
    for _ in range(k):
        a,b=b,a+b
    return a


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--through',type=int,default=8)
    args=parser.parse_args()
    for n in range(1,args.through+1):
        men,women=construct(n)
        count=sum(all(women[w].index(i)>women[w].index(p.index(w))
                      for i in range(n) for w in men[i][:men[i].index(p[i])])
                  for p in permutations(range(n)))
        assert count==fibonacci(n+1)
        print(n,count)


if __name__=='__main__':
    main()
