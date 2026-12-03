"""Floating-point candidate discovery only; verify.py certifies the rounded law."""
from math import exp
from random import Random

def score(z, steps=512):
    rewards=sorted(z[:4])+[1.0]; rates=z[4:]
    if min(rewards)<.01 or max(rewards[:-1])>.99 or min(rates)<.01: return -100
    v=[0.0]*5
    for _ in range(steps):
        v=[0.0]+[v[j]+sum(l*max(0,a-v[j]+v[j-1]) for a,l in zip(rewards,rates))/steps for j in range(1,5)]
    prophet=0.; prev=0.
    for i,a in enumerate(rewards):
        l=sum(rates[i:]); prophet+=(a-prev)*(4-exp(-l)*(4+3*l+l*l+l**3/6)); prev=a
    return prophet-v[4]

def main():
    z=[.25,.4,.55,.7,2.7,1.5,1.5,1.2,1.9]
    best=score(z); rng=Random(42)
    for stage,delta in enumerate([.25,.12,.06,.03,.015,.007,.003]):
        for _ in range(130):
            i=rng.randrange(9); q=z.copy(); q[i]+=rng.choice([-1,1])*delta*(1 if i<4 else 5)
            s=score(q)
            if s>best: z,best=q,s
        print(best,z,flush=True)
if __name__=='__main__': main()
