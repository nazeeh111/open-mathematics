"""Exact contraction certificates for four-index reshufflings of the square input."""
import argparse
from fractions import Fraction
from itertools import permutations, product
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from factor_dictionary import matrix_rank, probe, projective_signed_vectors
from flips import load

SEEDS = ('baseline48.json', 'alternative/cloudroom-shear-2.json')
VECTORS = list(projective_signed_vectors())
CERTIFICATE = HERE / 'gauge-probes.json'


def profiles():
    """Exactly the distinct rank profiles of a 2x2 reshape after relabeling."""
    distinct = {}
    for order in permutations(range(4)):
        ranks = tuple(1 + (v[order[0]]*v[order[3]] != v[order[1]]*v[order[2]])
                      for v in VECTORS)
        distinct.setdefault(ranks, order)
    assert len(distinct) == 3
    return list(distinct)


def data(seed):
    forms = [triple[0] for triple, scale in load(HERE.parent / seed)]
    supports = [probe(p,q,forms) for p,q in product(VECTORS,repeat=2)]
    eight = [s for s in supports if len(s)==4]
    assert len(eight)==8 and len(set(sum(eight,[])))==32
    assert all(matrix_rank(f)+sum(i in s for s in eight)==2 for i,f in enumerate(forms))
    return supports


def discover(supports, demand):
    import numpy as np
    from scipy.optimize import linprog
    incidence = np.zeros((len(supports),48))
    for i,s in enumerate(supports):
        incidence[i,s]=1
    lp=linprog(np.ones(48), A_ub=-incidence, b_ub=-np.asarray(demand))
    assert lp.success
    return [[i,str(Fraction(float(-v)).limit_denominator(10000))]
            for i,v in enumerate(lp.ineqlin.marginals) if v < -1e-8]


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--discover',action='store_true')
    args=parser.parse_args()
    cert={} if args.discover else json.loads(CERTIFICATE.read_text())
    for seed in SEEDS:
        supports=data(seed)
        result=[]
        for a,left in enumerate(profiles()):
            for b,right in enumerate(profiles()):
                demand=[4*x*y for x,y in product(left,right)]
                key=f'{seed}:{a},{b}'
                if args.discover:
                    cert[key]=discover(supports,demand)
                weight=[Fraction(0)]*48
                bound=Fraction(0)
                for index,value in cert[key]:
                    w=Fraction(value)
                    assert w>0 and 0<=index<len(supports)
                    bound+=w*demand[index]
                    for i in supports[index]:
                        weight[i]+=w
                assert max(weight)<=1 and bound>=48
                result.append(str(bound))
        print(seed, 'certified lower bounds', ' '.join(result))
    if args.discover:
        CERTIFICATE.write_text(json.dumps(cert,indent=1)+'\n')


if __name__=='__main__':
    main()
