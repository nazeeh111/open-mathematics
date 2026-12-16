"""Linear tests on original lag sums at lengths 82 and 164.

Read the full list from the 164 paper, introduce both orientations,
independently solve the sign equations and evaluate the original rows.
The last column of the table is ignored.
"""

from collections import Counter
from modular import smaller, larger, parity, check_parity
from replay import ones, star, product, lag

if not __debug__:
    raise RuntimeError("verification requires assertions")

WEIGHTS={20:2,52:1,60:1,72:1,10:-1,22:-1,28:-1,34:-1,48:-1,62:-1}


# The short check also detects the long nonregular family, in both placements.
SHORT={2,4,6,14,16,20,21,28,34,50,58,66,70}
TEN={2,4,6,12,14,16,20,28,34,74}
FIFTEEN=TEN|{8,32,40,56,68}


def pack(sites):
    return sum(1<<i for i in sites)


def hit(digits,positions,forced,examples):
    assert all(z&pack(positions) for z in digits)
    examples=examples+[{i} for i in forced]
    assert len(positions)==len(examples)
    used=0
    for supp in examples:
        z=pack(supp)
        assert z in digits and z&used==0
        used|=z
    print('distinct digit rows',len(digits),'minimum number of inspected lags',len(positions))


def rank_and_minimum(rows):
    # Reduce the constraints, put the constant at site zero.
    bad,eq=lag.eliminate(enumerate(z|1 for z in rows))
    assert not bad and len(eq)==26
    base=[z for z,_ in eq.values()]
    vectors=[sum(((z>>i)&1)<<j for j,z in enumerate(base)) for i in range(82)]
    # In a minimum solution neither a zero column nor two equal columns
    # are used. Keep one occurrence per different nonzero column.
    distinct={}
    piv={}
    deps=[]
    for i,z in enumerate(vectors[1:],1):
        if not z or z in distinct:
            continue
        distinct[z]=i
        use=1<<i
        while z:
            a=z.bit_length()
            if a not in piv:
                piv[a]=z,use
                break
            v,u=piv[a]
            z^=v
            use^=u
        if not z:
            deps.append(use)
    assert (len(distinct),len(piv),len(deps))==(33,26,7)
    goal=vectors[0]
    value=0
    while goal:
        v,u=piv[goal.bit_length()]
        goal^=v
        value^=u
    all_masks=[value]
    for dep in deps:
        all_masks.extend([v^dep for v in all_masks])
    assert len(set(all_masks))==128
    assert all((v&z).bit_count()%2 for v in all_masks for z in rows)
    best=min(v.bit_count() for v in all_masks)
    minima=[v for v in all_masks if v.bit_count()==best]
    assert best==13 and minima==[sum(1<<j for j in SHORT)]
    print('82 digits: rank',len(eq),'distinct nonzero columns',len(distinct),
          'minimum support',best,'lags',sorted(SHORT))


def shorter():
    rows=[]
    count=cases=0
    mask=sum(1<<j for j in SHORT)
    table=smaller(41,None)
    assert len(table)==len(set(table))==76
    families=[]
    words=set()
    for s,t in table:
        assert s&1 and t&1 and s^star(s,82)==t^star(t,82)==ones(82)
        assert product(s,t)^product(ones(82),s&t)==1<<81
        ans=parity(82,s,t)
        if ans is None:
            continue
        x,vs=ans
        count+=1<<len(vs)
        cases+=1
        # The digits of the sums divided by 16 are quadratic in the
        # free sign bits. These are all points of weight at most two.
        inputs=[x]+[x^v for v in vs]+[x^v^w for i,v in enumerate(vs) for w in vs[:i]]
        block=[]
        for a in inputs:
            sums=check_parity(82,s,t,a)
            z=sum(((u//16)&1)<<i for i,u in enumerate(sums,1))
            assert (z&mask).bit_count()%2==1
            rows.append(z)
            block.append(z)
        c=block[0]
        dirs=[v^c for v in block[1:len(vs)+1]]
        # Every mixed quadratic coefficient is zero in this case.
        assert block[len(vs)+1:]==[c^v^w for i,v in enumerate(dirs) for w in dirs[:i]]
        subsets={c}
        for v in dirs:
            subsets|={z^v for z in subsets}
        assert len(subsets)&(len(subsets)-1)==0
        families.append((len(vs),len(subsets).bit_length()-1))
        words|=subsets
    assert sorted(families)==sorted([(3,0),(4,1),(16,13),(21,9)]*2)
    assert len(words)==8706
    assert (count,cases)==(4325424,8)
    rank_and_minimum(rows)
    # Ordinary and even-site placements of the actual shorter samples.
    repeated=[sum(1<<(2*i) for i in lag.ones(z)) for z in rows]
    longer=rows+repeated
    bad,_=lag.eliminate(enumerate(z|1 for z in longer))
    assert bad
    proof=[longer[i] for i in lag.ones(bad)]
    assert len(proof)%2==1
    total=0
    for z in proof:
        total^=z
    assert total==0
    print('164: incompatible single check on',len(proof),'regular examples')
    v=sum(1<<i for i in range(4,37,8))
    digits=words|{pack(2*i for i in lag.ones(q)) for q in words}|{v}
    assert len(digits)==17408
    singles={2,4,14,20,28,34}
    short=[{6,22,30},{16,24,18},{3,12,21,27,36},{10,26,42,58,74}]
    hit(words,TEN,singles,short)
    hit(digits,FIFTEEN,singles|{8,40,56,68},short+[{32,48,60}])
    double=sum(1<<(2*i) for i in SHORT)
    assert (mask&v).bit_count()%2 and (double&v).bit_count()%2
    assert all((mask&a).bit_count()%2 or (double&a).bit_count()%2 for a in longer)
    print('164: both checks detect the nonregular family, regular placements covered')


def verify():
    n=164
    table=larger(41)
    union=set(table)|{(t,s) for s,t in table}
    assert len(table)==len(set(table))==2635 and len(union)==5258
    reg={ones(n)//(1+(1<<d)) for d in (1,2,41,82)}
    lengths=Counter()
    totals=Counter()
    assert all(k%2==0 for k in WEIGHTS)
    for s,t in sorted(union):
        assert s&1 and t&1 and s not in reg and t not in reg
        assert s^star(s,n)==t^star(t,n)==ones(n)
        assert product(s,t)==product(ones(n),s&t)
        result=parity(n,s,t)
        if result is None:
            continue
        x,vs=result
        lengths[len(vs)]+=1
        assert len(vs)<=5
        for i in range(1<<len(vs)):
            if i:
                x^=vs[(i&-i).bit_length()-1]
            sums=check_parity(n,s,t,x)
            score=sum(sums[k-1]*c for k,c in WEIGHTS.items())
            assert score%64==32
            assert any(sums[j-1]%64 for j in FIFTEEN)
            totals[score]+=1
    assert lengths=={3:4,4:20,5:2}
    assert totals=={-224:16,-160:16,-96:48,-32:240,32:80,160:16}
    print("164 dimensions",dict(sorted(lengths.items())))
    print("164 weighted ordinary lag sums",dict(sorted(totals.items())))


if __name__=='__main__':
    shorter()
    verify()
