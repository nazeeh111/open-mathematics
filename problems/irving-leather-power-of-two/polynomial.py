"""Exact arithmetic for the antichain polynomial comparison at order eight."""
from pathlib import Path

if not __debug__:
    raise RuntimeError("enable assertions")
root = Path(__file__).resolve().parent
cost = {int(e)-8:int(c) for e,c in (s.split() for s in
        (root/'cut-rank-budgets.txt').read_text().splitlines())}
assert set(cost) == set(range(57))
assert all(cost[d] <= cost[d+1] for d in range(56))
assert cost[53] <= 258

# A cycle of length at least six cannot contribute to a larger value.
for length in (6,7,8):
    limit = 56 - length
    both = limit + (8-length)*(7-length)
    best = max(cost[i] + cost[j] for i in range(limit+1)
               for j in range(limit+1) if i+j <= both)
    assert best <= 258
    print("long", length, best)

# Exact-rank budget at the central cut of two four-element grids.
rank4 = next(s for s in (root/'rank-three-exact.txt').read_text().splitlines()
             if s.startswith("Rank 4 by stable-pair budgets"))
B4 = list(map(int, rank4.split(':')[1].split()))
assert len(B4)==57 and B4==sorted(B4)
grid = max(B4[c+8]+B4[56-c]-16 for c in range(16,25))
assert grid==266
print("rank 8, 17 cuts",grid)

# Use the sharp counts in the classified ranks, rounded up to 267.
rows = (root/'classify-join.txt').read_text().splitlines()
assert rows[-1]=="closed 63 tests, ceiling 267"
tested = [list(map(int,line.split()[1:])) for line in rows if line.startswith('test ')]
assert len(tested)==len({(p,c,sig) for p,c,sig,_,_ in tested})==63
assert all(upper < need for p,c,sig,upper,need in tested)

# For x >= 1, a larger total and larger last two coordinates help,
# and fewer singletons help. The incidence bound controls triples.
rank_caps = {-1:252,0:252,1:252,2:252,3:261,4:266,5:267,6:267,
             7:267,8:267,9:230,10:250,11:254}
print("rank d t_min cuts_max mass_max pairs triples A B C D")
for r,cap in rank_caps.items():
    d = 0 if r<0 else 4+2*r
    wmax = 0 if r<0 else 2*r+int(r%4==0)
    cases = [(wmax,cap)] if r!=8 else [(17,grid),(16,cap)]
    for w,top in cases:
        # 5t-3d >= 54 is necessary above 258.
        for t,mass in [(d,min(258,top)),(max(d,(54+3*d+4)//5),top)]:
            if (mass<=258 and t>d) or (mass<=258 and 2*d>53):
                continue
            v = (mass-1-t+w-d)//2
            u = mass-1-t-w-v
            A=268-mass
            B=(114-u)+2*(100-v)+3*(25-w)
            C=(100-v)+3*(25-w)
            D=25-w
            # Difference divided by x at x=1+h, h >= 0.
            assert A>0 and D>0
            assert ((B>=0 and C>=0) or
                    (C>0 and 4*A*C>B*B) or (B>0 and 4*B*D>C*C))
            print(r,d,t,w,mass,u,v,A,B,C,D)

lines=(root/'rank-polynomial.txt').read_text().splitlines()
assert lines[0]=='nodes 2214913 words 307200'
complete=[list(map(int,line.split())) for line in lines[1:]]
assert sum(row[-1] for row in complete)==307200
assert all(len(row)==6 and all(0<=x<=y for x,y in
           zip(row[:-1],[1,28,114,100,25])) for row in complete)
assert any(row[:-1]==[1,28,114,100,25] for row in complete)
print("rank 12 coefficientwise check",len(complete))
