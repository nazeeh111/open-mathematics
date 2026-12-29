# Two calculations for the length-333 Legendre pair problem

The unrestricted problem remains open. A sign word has 333 entries,
each equal to 1 or −1. Its length-37 margin is the list of sums in
the 37 residue classes. A comparison at distance eight means the
words disagree in exactly eight places after the chosen alignment.

## Unit sum at length 37

Suppose the half-sum of the two margins is 1 at a single position
and zero elsewhere. The half-difference is then three times the
quadratic character modulo 37, up to sign and a common translation.
In this case the half-sum at length 111 must have sum of absolute
values **at least eleven**. This implies at least eleven agreements
of the actual signs in that alignment. No multiplier is assumed.

Run the independent checker from this directory with Python 3.10
or later, with assertions enabled. No external packages are needed.

```sh
python3 -B units.py
```

It rebuilds the three sets of noncentral cases, the possible row
sums and each degree-36 norm. It checks divisibility, prime
certificates, admissible choices of prime ideals and, where needed,
the integer vector inequality. The central cases also use the
root-of-unity argument in the paper.

| Mass at length 111 | Classes | Choices requiring a vector | Smallest positive gap |
|---:|---:|---:|---:|
| 5 | 4 | 2 | 9,486 |
| 7 | 14 | 8 | 6,672 |
| 9 | 849 | 35 | 4,232 |

In `units.json`, each case begins with a sparse list of index and
value pairs, the norm and the first obstruction used. The remaining
entries depend on that obstruction. The functions `process`,
`pairs_for` and `check_vectors` in `units.py` specify the format.
Prime witnesses use the factors of the preceding integer with
multiplicities.

## Distances from the fourteen margins

```sh
python3 -B margins.py
```

This short check starts with the fourteen length-37 margin pairs
in `pairs.json`. Each row contains four positive and four negative
positions for the half-difference, the half-sum and the two minima
for the reversed orientation. The program tests every length-37
lag, distinguishes all fourteen classes under signed affine maps
of the half-difference and checks the stabilizers of the lag values
modulo three. It computes the two distance intervals in the paper.
This short check alone does not establish completeness of the list.
