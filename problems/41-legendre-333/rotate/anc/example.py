"""Exact sign example for the figure. No search code or packages required."""
if not __debug__:
    raise RuntimeError("Run with assertion checking enabled.")

first = (
    '+-+-+-++---++---++++--++--+++-+--++--'
    '++-+---+--+++-+-+----+-+--++--+--+--+'
    '++--+-++---++--+++++-----+-++-++--+-+'
    '+++++--+++++-++-----++--+++-++--+-++-'
    '-+-++---+++-+++-+--+--+--+-++++-++--+'
    '--+----+-++----+-----+---++++--+++--+'
    '++-+++++-++++---++--++---++---+--++++'
    '-+-+-+--+++----+--+--+++++--++++-++--'
    '---+++---+-+++--+---++--+-++------+++'
)
second = (
    '--++-+++---+--+----++++++-+--++-++---'
    '+-+---+-+----+++-+++--++++--++++---+-'
    '--+-++-+-+-+++---++++++-+--+-+-++-+++'
    '++---++-++++-+-+--+---+------++++-+--'
    '-+++-++-+-+--+-+++-++---+--+----+---+'
    '+-+-+++++---+-++-++-+--++-++-+-++--++'
    '+--+++--+---++++-+-+--++--+----+++-+-'
    '++--------+--++++-+++--+-+--++-+-+-+-'
    '--+---+-++----+-+++-++++++--+-----++-'
)
pair = [[1 if t == '+' else -1 for t in word] for word in [first,second]]
assert all(len(v)==333 and set(v)=={'+','-'} for v in (first,second))
assert all(sum(v)==1 for v in pair)


def project(x, d):
    return [sum(x[j::d]) for j in range(d)]


def lag(words, s):
    return sum(z[i]*z[(i+s)%len(z)] for z in words for i in range(len(z)))


def get(x,t,j):
    return x[(37*t+75*j)%111]


slopes = []
for d in [1,3,9,37,111]:
    rows = [project(x,d) for x in pair]
    assert all(lag(rows,s)==668*(s==0)-666//d for s in range(d))
    if d==9:
        assert rows==[[-3,-3,5,-3,7,3,-3,-5,3],[-5,1,7,-3,-1,15,-3,1,-11]]
    if d!=111:
        continue
    for x,w in zip(pair,rows):
        for j in range(37):
            for t in range(3):
                assert all(get(w,t,j)==get(w,t,u*j) for u in (10,-1))
        for t in range(3):
            for h in range(6):
                s = get(w,t,2**h)
                if abs(s)==3:
                    continue
                v = []
                for sign in (1,-1):
                    positions = []
                    for k in range(3):
                        j = sign*2**h*10**k % 37
                        index, = [i for i in range(j,333,37) if i%3==t and x[i]==-s]
                        positions.append((index%9)//3)
                    a,b,c = positions
                    assert (b-a)%3==(c-b)%3==(a-c)%3
                    v.append((b-a)%3)
                assert v[0]==v[1]
                slopes.append(v[0])
assert len(slopes)==27 and any(slopes)
out = [lag(pair,s) for s in range(333)]
# Independent check by intersection sizes of translated negative supports.
neg = [{i for i,a in enumerate(v) if a==-1} for v in pair]
assert all(len(A)==166 for A in neg)
for s in range(333):
    matches = sum(len(A & {(i-s)%333 for i in A}) for A in neg)
    assert out[s]==4*matches-662
errors = [out[9*k]+2 for k in range(1,19)]
assert errors==[-12,0,0,0,4,-36,0,0,4,-12,24,4,28,0,0,4,0,-8]
assert out[0]==666 and sum(v!=-2 for v in out[1:])==292
print("Both sums, all proper projections, 27 opposite pairs and all 333 lags checked.")
print("Errors for 9, 18, ..., 162",errors)
