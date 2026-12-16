"""A compact certificate excluding one linear test at length 164.

For each affine image b+V try using zero, one or two rows. A singleton
contributes b+v and a pair contributes v by taking b and b+v. Binary
elimination finds choices whose total is zero. The certificate is
checked directly on original sign rows independently of that search."""
from itertools import product, combinations_with_replacement
from folded_digits import table, Lags, combine, basis, digit, lags, indices, mask, rev

def place(word,k):
    return mask(k*i for i in indices(word))

class Family:
    def __init__(self,s,t,seq,z,g,k):
        self.s, self.t, self.k = s,t,k
        self.z, self.g = z,[]
        def row(u):
            return place(digit(seq.direct(u)[2],16),k)
        self.v = row(z)
        self.V = []
        for e in g:
            v = self.v ^ row(z ^ e)
            if basis(self.V + [v])[0] > len(self.V):
                self.V.append(v)
                self.g.append(e)
        self.count = (1 << len(self.V))-1

    def witness(self,r):
        seq = Lags(82)
        seq.setup(self.s,self.t)
        x,y,_ = seq.direct(self.z ^ combine(self.g,r))
        other = rev(y,82)
        if self.k == 1:
            p = x | (other << 82)
            q = p ^ (((1 << 82)-1) << 82)
        else:
            p = place(x,2) | (place(other,2) << 1)
            q = p ^ mask(range(1,164,2))
        a = digit(lags(p,q,164),32)
        assert a == (self.v ^ combine(self.V,r))
        return p,q,a

def families():
    short = table("82","6555e3f2ab181b153f494dde61bafc00cee86b4c6de397435ba6561f6d9e770d")
    seq = Lags(82)
    out = []
    for s,t in sorted(short):
        if s > t:
            continue
        seq.setup(s,t)
        sol = seq.solve()
        if sol:
            z,g = sol
            for k in (1,2):
                out.append(Family(s,t,seq,z,g,k))
    assert len(out)==8
    return out

def candidates(F):
    for lengths in sorted(product(range(3),repeat=len(F)), key=sum):
        if sum(lengths)%2 == 0:
            continue
        cols, target = [],0
        for n,f in zip(lengths,F):
            if n:
                cols.extend(f.V)
            if n==1:
                target ^= f.v
        _,kernel,reduce = basis(cols)
        bad,r = reduce(target)
        if not bad:
            yield lengths,r,kernel

def rows(F,lengths,r):
    rep = []
    for n,f in zip(lengths,F):
        if n:
            if n==2:
                rep.append((f,0))
            rep.append((f,r & f.count))
            r >>= len(f.V)
    return rep

def main():
    F = families()
    assert len(F)==8
    count=0
    for a,b,c in combinations_with_replacement(F,3):
        _,_,project=basis(a.V+b.V+c.V)
        remainder,_=project(a.v^b.v^c.v)
        assert remainder
        count+=1
    assert count==120
    print(count,"affine triples, none contains a zero sum")
    shortest = None
    best = None
    for lengths,r,kernel in candidates(F):
        if shortest is None:
            shortest = sum(lengths)
        if sum(lengths)>shortest:
            break
        for coeff in range(1 << min(9,len(kernel))):
            rep = rows(F,lengths,r ^ combine(kernel,coeff))
            weight = sum((f.v ^ combine(f.V,b)).bit_count() for f,b in rep)
            if best is None or weight < best[0]:
                best = weight,rep
    assert shortest==5
    print("Minimum odd dependence size",shortest)
    total = 0
    assert len(best[1])%2
    for f,u in best[1]:
        x,y,a = f.witness(u)
        print("164",sorted(indices(a)),hex(x),hex(y))
        total ^= a
    assert not total
    print("zero XOR on",len(best[1]),"regular pairs")

if __name__ == "__main__":
    main()
