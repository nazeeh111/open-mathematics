"""Differential checks of sparse sample rejection certificates.

The finite checker lists fitting sums, computes the first crossing by
direct division and scans counts. It reads ratio codes independently of
the program generator. Only the production search avoids these scans.
"""
from collections import Counter
from fractions import Fraction
from math import gcd
from random import Random
from unittest.mock import patch

import sample_certificate as sc
import sample_split as ss


def wall(A,u,v,m,z):
    return max(((A-j*v)//u)*m+j*z for j in range(A//v+1))


def crossing(A,u,v):
    P = A//u
    # The largest minimizing slope is active just after the crossing.
    return -min((Fraction(P+1-(A-j*v)//u,j),-j)
                for j in range(1,A//v+1))[1]


def direct(A,B,u,v,K,J,rows):
    P,Q = A//u,B//u
    c,e = P*Q,(P+1)*Q
    demands = []
    for kind,m,z in rows:
        assert 0<m and 0<=z and gcd(m,z)==1
        if kind == 2:
            X = wall(A,u,v,m,z)-P*m
            assert 0<=X<=m and m<=A//v and z<=P+1
            demands.append((m-X,X,K*z))
        else:
            assert kind in (0,1) and m<=B//v and z<=Q+1
            Y = wall(B,u,v,m,z)
            bound = ((P+kind)*Y-J*z)//m
            if kind:
                e = min(e,bound)
            else:
                c = min(c,bound)
    # A lower request only gains by maximizing both heights.
    c = min(c,e-Q)
    return c>=0 and all(i*c+j*e>=v for i,j,v in demands)


def solutions(args,mode,group):
    W,H,u,v,n = args
    a,b = sorted((u,v))
    specs = ((W,H,a,b),(H,W,b,a))
    s,t = ((B//u)*crossing(A,u,v) for A,B,u,v in specs)
    flags = ((True,True),(t<s,s<=t),(False,False))[mode]
    admitted = []
    for k in range(n+1):
        l = n-k
        if k>(W//b)*(H//a) or l>(W//a)*(H//b):
            continue
        for idx,((A,B,u,v),width) in enumerate(zip(specs,flags)):
            if width != (k<=(B//u)*crossing(A,u,v)):
                break
            if width:
                K,J = k,l
            elif l<=(A//u)*crossing(B,u,v):
                A,B,K,J = B,A,l,k
            else:
                break
            rows = [r[1:] for r in group if r[0]==(idx==0)]
            if not direct(A,B,u,v,K,J,rows):
                break
        else:
            admitted.append(k)
    return admitted


def regressions():
    args = (6,6,1,4,9)
    triple = ((False,2,4,1),(False,0,4,1),(False,1,4,1))
    proof = (triple,(),())
    assert sc.verify(*args,proof)
    first,second,third = sc._branches(ss._board(*args),9)
    assert second is None and third is None
    fixed,available = first
    assert [available[x] for x in triple] == [
        (1,0,0,-2,-2,0), (-1,0,0,4,0,-3), (-1,0,0,0,4,3)]
    # Without coordinate boxes the three rows have unbounded real
    # solutions. The checker keeps the boxes even on a single row.
    for i,value in enumerate((6,36,42,1,2)):
        assert tuple(int(j==i) for j in range(5))+(value,) in fixed
    for i in range(3):
        rest = triple[:i]+triple[i+1:]
        assert not sc.verify(*args,(rest,(),()))
        assert solutions(args,0,rest)
    assert not solutions(args,0,triple)
    with patch.object(ss._Board,'programs',side_effect=AssertionError), \
         patch.object(ss._Board,'find',side_effect=AssertionError):
        assert sc.verify(*args,proof)
    assert sc.verify(*args,(triple[::-1],(),()))
    assert sc.exclusion(*args)==proof
    assert not sc.verify(6,6,1,4,8,proof)
    for bad in [None,[],(),proof[:2],proof+((),),list(proof),((),(),()),
                (list(triple),(),()),(triple,triple,()),(triple*11,(),()),
                (triple+triple,(),())]:
        assert not sc.verify(*args,bad)
    for badrow in [(0,2,4,1),(False,True,4,1),(False,2,4,True),
                   (False,2,4.0,1),(False,2,4,1,0),(False,2,8,2),
                   (False,2,0,1),(False,2,4,-1),(False,3,4,0),None,
                   (True,1,2**2000,1),[False,2,4,1],(False,2,{},1)]:
        assert not sc.verify(*args,(triple+(badrow,),(),()))
    for easy in [(2,5,3,5,1),(5,5,2,2,5),(9,2,2,4,3)]:
        assert sc.exclusion(*easy)==((),(),())
        assert sc.verify(*easy,((),(),()))
        assert not sc.verify(*easy,proof)
    print("Bounded sparse regression and malformed certificates passed",flush=True)


def compare():
    rng = Random(79879)
    cases = [(6,6,1,4,9),(14,13,3,4,15),(24,22,3,5,35),
             (109,109,7,12,141),(214,116,11,17,132),(37,30,3,8,46)]
    for _ in range(60):
        a,b = sorted(rng.sample(range(1,13),2))
        W,H = (rng.randint(b,5*b) for _ in range(2))
        n = max(1,W*H//(a*b)-rng.randrange(-1,2))
        cases.append((W,H,a,b,n))
    stats = Counter()
    for case in cases:
        W,H,a,b,n = case
        proof = sc.exclusion(*case)
        board = ss._board(*case)
        good = [k for k in range(n+1) if board.accepts(n,k)]
        assert (proof is None)==bool(good), (case,good,proof)
        branches = list(sc._branches(board,n))
        full = []
        for mode,branch in enumerate(branches):
            if branch is None:
                assert not solutions(case,mode,())
                continue
            _,available = branch
            full.extend(solutions(case,mode,tuple(available)))
            stats['nonempty branches'] += 1
        assert full==good, (case,full,good)
        if proof is None:
            continue
        assert sc.verify(*case,proof)
        assert sc.verify(3*W+2,3*H+1,3*b,3*a,n,proof)
        assert all(len(group)<=32 for group in proof)
        stats['certificates'] += 1
        for mode,group in enumerate(proof):
            assert not solutions(case,mode,group)
            for j in range(len(group)):
                smaller = group[:j]+group[j+1:]
                assert solutions(case,mode,smaller), (case,mode,j)
                stats['necessary rows'] += 1
        if case==(214,116,11,17,132):
            assert all(proof)
            for i in range(3):
                assert not sc.verify(*case,proof[:i]+((),)+proof[i+1:])
    print('Independent certificate tests',len(cases),dict(stats),flush=True)


def large():
    for r in (20,200,2000):
        N = 2**r+3
        W = 4*N+2
        args = W,W,1,4,W*W//4
        proof = sc.exclusion(*args)
        assert proof is not None and sc.verify(*args,proof)
        assert sum(map(len,proof))<=96
    print("Large exclusion through 2001-bit parameters",flush=True)


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Run without -O to enable assertions')
    regressions()
    compare()
    large()
