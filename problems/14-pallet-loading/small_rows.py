"""Bit words and signed digit search for sparse nonnegative integer equations.

Every equation has at most three distinct terms with coefficients +1 or -1.
Read a word by exact elimination. Finding a word is a separate operation.
See forced-crossings.tex for completeness and the product bound.
"""
from math import gcd


def require(condition, message="invalid sparse word"):
    if not condition:
        raise ValueError(message)


def _add(table, row):
    """Insert a sparse equation in echelon form, keeping primitive rows."""
    while row:
        i = min(row)
        if i not in table:
            table[i] = row
            return True
        p = table[i]
        a,b = p[i],row[i]
        work = {j:a*x for j,x in row.items()}
        for j,x in p.items():
            work[j] = work.get(j,0)-b*x
        d = gcd(*work.values())
        row = {j:x//d for j,x in work.items() if x}
    return False


def _gamma(v):
    bits = format(v+1, "b")
    return "0"*(len(bits)-1)+bits


class Equations:
    def __init__(self, size):
        require(type(size) is int and size>=0)
        self.n = size
        self.rows = []

    def new(self):
        i = self.n
        self.n += 1
        return i

    def equal(self, rhs, *terms):
        """Add sum(c*x[j])=rhs. Supply each term as (j,c)."""
        require(type(rhs) is int and len(terms)<=3 and len(dict(terms))==len(terms))
        require(all(type(j) is int and 0<=j<self.n and type(c) is int and abs(c)==1
                    for j,c in terms))
        self.rows.append((terms,rhs))

    def valid(self, z):
        return (len(z)==self.n and all(type(x) is int and x>=0 for x in z)
                and all(sum(z[j]*c for j,c in terms)==rhs for terms,rhs in self.rows))

    def describe(self, z):
        """Give a short word for the supplied point when its basis allows it."""
        require(self.valid(z), "infeasible point")
        columns = [{} for _ in z]
        for i,(terms,_) in enumerate(self.rows):
            for j,c in terms:
                columns[j][i] = c
        table, mask = {}, ["0"]*self.n
        for j in sorted(range(self.n),key=lambda j:-z[j]):
            if _add(table,columns[j]):
                mask[j] = "1"
        s = "".join(mask)+"".join(_gamma(x) for x,b in zip(z,mask) if b=="0")
        return s if len(s)<=3*self.n else None

    def restore(self, word):
        """Read an independent column set and the other values. No search."""
        n = self.n
        require(type(word) is str and n<=len(word)<=3*n and not set(word)-{"0","1"})
        z, pos = [None]*n,n
        for i,b in enumerate(word[:n]):
            if b=="1":
                continue
            j = word.find("1",pos)
            require(j>=0)
            pos = 2*j-pos+1
            require(pos<=len(word))
            z[i] = int(word[j:pos],2)-1
        require(pos==len(word))
        table = {}
        for terms,rhs in self.rows:
            row = {i:c for i,c in terms if z[i] is None}
            rhs -= sum(z[i]*c for i,c in terms if z[i] is not None)
            if rhs:
                row[n] = -rhs
            _add(table,row)
            require(n not in table, "inconsistent equations")
        for i in reversed(range(n)):
            if z[i] is not None:
                continue
            require(i in table, "dependent columns")
            row = table[i]
            t = row.get(n,0)+sum(c*z[j] for j,c in row.items() if i<j<n)
            q,r = divmod(-t,row[i])
            require(r==0 and q>=0, "nonintegral or negative value")
            z[i] = q
        require(self.valid(z))
        return tuple(z)

    def _parity(self):
        # Eliminate modulo two once. Witness masks remember the original rows.
        pivot, zero = {}, []
        for i,(terms,_) in enumerate(self.rows):
            a = sum(1<<j for j,_ in terms)
            b = 1<<i
            while a:
                j = a.bit_length()-1
                if j not in pivot:
                    pivot[j] = a,b
                    break
                u,v = pivot[j]
                a,b = a^u,b^v
            else:
                zero.append(b)
        free = [i for i in range(self.n) if i not in pivot]
        def choices(right):
            if any((v & right).bit_count()%2 for v in zero):
                return
            for code in range(1<<len(free)):
                word = sum(((code>>k)&1)<<j for k,j in enumerate(free))
                for j in sorted(pivot):
                    a,b = pivot[j]
                    x = ((a & word).bit_count()+(b & right).bit_count())%2
                    word |= x<<j
                yield tuple((word>>j)&1 for j in range(self.n))
        return choices

    def least(self, bits):
        """Least feasible vector in [0,2^bits) in lexicographic order, or None.

        Search may be exponential in the number of columns and rows. A
        one-bit step keeps only the best low part for each signed carry.
        """
        require(type(bits) is int and bits>=0)
        choose = self._parity()
        zero = (0,)*len(self.rows)
        state = {zero:(0,)*self.n}
        end = max([bits]+[abs(rhs).bit_length() for _,rhs in self.rows])
        for r in range(end):
            target = [(-1 if rhs<0 else 1)*((abs(rhs)>>r)&1) for _,rhs in self.rows]
            new = {}
            for carry,z in state.items():
                base = [c-t for c,t in zip(carry,target)]
                parity = sum((v&1)<<i for i,v in enumerate(base))
                if r<bits:
                    digits = choose(parity)
                else:
                    digits = [] if parity else [(0,)*self.n]
                for d in digits:
                    nxt = tuple((v+sum(d[j]*c for j,c in terms))//2
                                for v,(terms,_) in zip(base,self.rows))
                    val = tuple(x+(y<<r) for x,y in zip(z,d))
                    if nxt not in new or val<new[nxt]:
                        new[nxt] = val
            if not new:
                return None
            state = new
        return state.get(zero)
