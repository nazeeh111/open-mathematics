"""Check the figures and the parameterized lower bound with exact arithmetic.

Run from the same directory as audit_ram.py.
"""
from itertools import product
from math import gcd
from audit_ram import front, reader
from audit_kernel import kernel
from audit_scans import evaluate

if not __debug__:
    raise RuntimeError("Run without -O to keep every assertion active.")


def digits(x):
    return max(1, x.bit_length())


def check_opening():
    k = 10000
    p = k*(k+1)
    z = (p+1, k, k, k+1, k)
    assert sum(map(digits, z)) == 83
    assert z[0]*z[1] == 1000100010000
    assert kernel(z) == (k, z, 2)
    q, waste, _ = front(z)
    assert q == z and waste == k
    ok, (slots, _) = reader(q, waste, "01")
    assert not ok and slots == 16*2+8*3+24
    assert 2*(z[4]+waste) == 40000
    print("Opening", z, "83 input bits, 40000 certificate bits, reader rejection slots", slots)


def check_word():
    z = 5,5,1,3,8
    word = "010000010000100101"
    q, waste, _ = front(z)
    assert q == z and waste == 1
    free = set(product(range(5), repeat=2))
    lengths = []
    starts = []
    for t in range(0,len(word),2):
        symbol = word[t:t+2]
        w,h = {"00":(1,3), "01":(3,1), "10":(1,1)}[symbol]
        x,y = min(free,key=lambda cell:cell[::-1])
        lengths.append(len(free))
        starts.append((x,y,w,h))
        cells = set(product(range(x,x+w),range(y,y+h)))
        assert cells <= free
        free -= cells
    assert not free
    assert lengths == [25,22,19,16,13,10,7,6,3]
    assert starts == [(0,0,3,1),(3,0,1,3),(4,0,1,3),(0,1,3,1),
                      (0,2,1,3),(1,2,1,3),(2,2,1,1),(2,3,3,1),(2,4,3,1)]
    assert 64*sum(s+1 for s in lengths) == 8320
    assert 8320+312+24+280+8 == 8944
    tests = [(word,True,8944), (word[:-2],False,304),
             (word[:12]+"01"+word[14:],False,8232), (word[:-1],False,312)]
    for code,yes,cost in tests:
        ok,(steps,_) = reader(q, waste, code)
        assert (ok,steps) == (yes,cost)
        assert evaluate(z,code)[0] == ok
    print("Figure 1 starts", starts)
    print("Figure 2 lengths", lengths, "and reader costs", [t[2] for t in tests])


def family():
    cases = [*range(2,20),31,64,127,256,513,1024,2048]
    for k in cases:
        p=k*(k+1)
        g=2**k
        z=(g*(p+1),g*k,g*k,g*(k+1),k)
        reduced=(p+1,k,k,k+1,k)
        assert gcd(z[2],z[3]) == g
        assert kernel(z) == (k,reduced,2)
        q,waste,(actions,peak) = front(z)
        assert q == reduced and waste == k
        L=sum(map(digits,z))
        assert L==4*k+digits(p+1)+3*digits(k)+digits(k+1)
        assert peak >= g and 1+digits(peak) >= k+2
        assert sum(64*(i*p+k+1) for i in range(1,k+1)) >= 32*p*p
        if k < 20:
            word="01"*k+"10"*k
            ok,(steps,_) = reader(q,waste,word)
            assert ok and steps>=32*p*p
            assert evaluate(z,word)[0]
            init = 8*(q[0]+q[1]+q[0]*q[1])
            expected = 16*(2*k+1)+8*(4*k+1)+24+init+8
            expected += 64*sum(i*p+k+1+i+1 for i in range(1,k+1))
            assert expected == steps
        assert (4*k+L+1) <= (8*k+6*digits(k+1)+2)
    print("Figure 3",len(cases),"normalized inputs through k=2048 with 18 complete words")


def ranks():
    for L in (5,11,83,10**5,2**100):
        i=20*(L+1)+36
        j=5*i+9
        f=i+1
        t=24000*(i+j+1)
        core=1000*(7*t+11+j)
        ready=13*f+j+43
        tested=20*f+2*j+21
        perfect=20*f+49
        calculated=ready+tested+perfect+core+j+14
        exact=calculated+(j+6)
        assert exact==20160101560*L+58128304599 < 2*10**11*(L+1)
    print("Expression coefficients checked. ArticleAudit.lean proves the exact identity.")


if __name__=="__main__":
    check_opening()
    check_word()
    family()
    ranks()
