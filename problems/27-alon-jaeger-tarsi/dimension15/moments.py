"""Find a violated histogram minor in the dimension-15 rational point."""
from fractions import Fraction
from itertools import combinations
from pathlib import Path
import json

def witness(data, side):
    mu = [Fraction(z)/4 for z in data[side][1]]
    second = [[Fraction(0) for _ in mu] for _ in mu]
    for i,x in enumerate(mu):
        second[i][i] = x
    for z,s,t,*_,amount in data["profiles"][side]:
        i,j = 15-z-s,15-z-t
        second[i][j] += Fraction(amount)
        second[j][i] += Fraction(amount)
    for i,j in combinations(range(1,16),2):
        det = ((second[i][i]-mu[i]**2)*(second[j][j]-mu[j]**2)
               -(second[i][j]-mu[i]*mu[j])**2)
        if det:
            print(side,i,j,det)
            return
    raise ValueError("No nonzero covariance minor")

if __name__ == "__main__":
    data = json.loads(Path(__file__).with_name("feasible_line15.json").read_text())
    for side in ("W","V"):
        witness(data,side)
