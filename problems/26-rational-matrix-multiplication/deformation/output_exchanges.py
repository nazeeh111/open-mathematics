"""Certify strict subset-size bounds by basis exchanges over the rationals."""
from itertools import combinations,product
from mixed_pool import ROOT, SEEDS, PRIME, bases, load, rank_mod


def main():
    for seed in SEEDS:
        outputs=[f[2] for f,_ in load(ROOT/seed)]
        groups=bases(outputs)
        graph=[set() for _ in outputs]
        for first,second in combinations(groups,2):
            for i,j in product(first,second):
                left=[outputs[k] for k in first if k!=i]+[outputs[j]]
                right=[outputs[k] for k in second if k!=j]+[outputs[i]]
                if rank_mod(left,PRIME)==16 and rank_mod(right,PRIME)==16:
                    graph[i].add(j)
                    graph[j].add(i)
        reached={0}
        pending=[0]
        while pending:
            new=graph[pending.pop()]-reached
            pending.extend(new)
            reached.update(new)
        assert len(reached)==48
        print(seed,'certified exchanges',sum(map(len,graph))//2,'connected vertices',len(reached))


if __name__=='__main__':
    main()
