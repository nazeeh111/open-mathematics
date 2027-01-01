"""Independent finite oracle tests of the increasing-target learner."""
from fractions import Fraction as Q
from phase_fit import learn, predict, batches
from cube_helpers import increasing, make_table, majority, size
from check_phases import Cube


def one(n, truth, s, *, stress=None):
    log = []
    def ask(x):
        assert 0 <= x < 1 << n
        log.append(x)
        return truth >> x & 1
    run = learn(n,s,Q(1,32),ask,stress=stress)
    assert not run.capped
    assert size(run.tree) == run.leaves
    assert run.leaves <= s**run.plan.rounds
    assert len(set(log)) == len(log) == run.query_count <= (n+1)*s
    assert len(run.primes) <= s
    errors = sum((truth >> x & 1) != predict(run.tree,x) for x in range(1<<n))
    if stress is None:
        assert errors*32 <= 1 << n
        assert run.leaves <= s
    for sign,row in run.primes:
        assert all((truth >> x & 1) == sign for x in range(1<<n)
                   if x & row == sign*row)
        witness = row if sign else ((1<<n)-1)^row
        assert all((truth >> (witness ^ i) & 1) != sign for i in batches._bits(row))
    return run, errors


if __name__ == "__main__":
    for n in range(5):
        for truth in increasing(n):
            s = Cube(n,truth).tree()[0]
            run,errors = one(n,truth,s)
            assert errors == 0 and run.leaves == s
        print("All minimum-size tasks", n, "bits", len(increasing(n)))
    truth = make_table(5,majority)
    for stress in (None,(Q(1,5),Q(1,16))):
        run,errors = one(5,truth,20,stress=stress)
        print("Majority of five", stress, "leaves and depths",run.depths,
              "calls",run.query_count,"states",run.states,
              "mass stops",run.losses_pruned,"errors",errors)
        assert errors == 0
        if stress is not None:
            assert run.depths[:2] == ((6,3),(20,5))
    # Take a disjunction of two terms and a rare conjunction.
    for n, lengths in ((6,(1,2,3)), (7,(2,2,3))):
        masks = [((1<<w)-1)<<sum(lengths[:i]) for i,w in enumerate(lengths)]
        table = make_table(n,lambda x: any(x & m == m for m in masks))
        s = Cube(n,table).tree()[0]
        run,errors = one(n,table,s)
        print("Term lengths", lengths, "leaves",run.leaves,"calls",run.query_count,
              "states",run.states,"errors",errors)
        assert errors == 0
