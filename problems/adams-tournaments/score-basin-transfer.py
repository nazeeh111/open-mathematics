"""Exact path transfer for a rotational triangle with a linearly ordered exterior."""
from itertools import permutations, product

def transfer(code, lanes):
    # code 0,1: apex beats none/all. 2..5: one/two out-neighbors, either orientation.
    out=(0,7,1,1,3,3)[code]; direction=(1,1,1,-1,1,-1)[code]
    words=[()]+[w for s in range(1,4) for w in permutations(range(3),s)
                if all((y-x)%3==direction%3 for x,y in zip(w,w[1:]))]
    T={}
    for state in product(range(3),repeat=len(lanes)):
        trans={}
        for paths in product(words,repeat=len(lanes)):
            flat=sum((list(w) for w in paths),[])
            if len(set(flat))!=len(flat):continue
            targets=[]
            for (s,t),a,path in zip(lanes,state,paths):
                if not path:targets.append([a]);continue
                if a==2 or (a==0 and not(out>>((path[0]-s)%3)&1)): break
                targets.append([1]+([2] if not(out>>((path[-1]-t)%3)&1) else []))
            else:
                for dest in product(*targets):trans[dest]=trans.get(dest,0)+1
        T[state]=trans
    return T

lanes=[((0,1),),((1,0),),((0,2),(2,1)),((1,2),(2,0))]
D=sum(3**len(ls) for ls in lanes)
initial=[];end=[]
ops=[[]for _ in range(6)]
for li,ls in enumerate(lanes):
    states=list(product(range(3),repeat=len(ls)))
    base=len(initial)
    for st in states:
        initial.append(int(all(a==0 for a in st)))
        end.append((+1 if li%2==0 else -1)*all(
            a==2 or a==0 and (t-s)%3==1 for a,(s,t) in zip(st,ls)))
    for code in range(6):
        T=transfer(code,ls)
        for i,st in enumerate(states):
            ops[code].append([(base+states.index(t),w)for t,w in T[st].items()])
def advance(values,code):
    new=[0]*D
    for v,ls in zip(values,ops[code]):
        for i,w in ls:new[i]+=v*w
    return new
def delta(v):return sum(a*b for a,b in zip(v,end))-1
def main():
    from collections import Counter
    # The extra constant state accounts for subtracting the direct arc.
    diagonal=Counter({1:1})
    for i,row in enumerate(ops[2]):
        assert all(j>=i for j,_ in row)
        diagonal[dict(row)[i]]+=1
    assert diagonal=={1:13,10:10,31:2}
    values=advance(initial,4)
    for k in range(D+1):
        observed=delta(values)
        numerator=905+90*k+(684*k-2525)*10**k
        assert 405*observed==numerator
        if k<=5:print(k,observed)
        values=advance(values,2)
    print('triangular diagonal and multiplicities',sorted(diagonal.items()))
    print('matching initial values',D+1)
if __name__=='__main__':main()
