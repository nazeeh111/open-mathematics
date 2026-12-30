"""One-bit axis and four self-delimiting fields for marked_prices.Price."""

from math import gcd

from marked_prices import Price, find, verify


def _field(value):
    """A nonempty canonical binary payload following its unary length."""
    word=format(value, 'b')
    return '1'*len(word)+'0'+word


def encode(A,B,a,b,n,price):
    """Return the reduced certificate, independent of the search procedure."""
    if not verify(A,B,a,b,n,price):
        raise ValueError("the price does not exclude the given count")
    z,v=price.z,price.v
    nums=(z.numerator,z.denominator,v.numerator,v.denominator)
    return str(int(price.flip))+''.join(_field(x) for x in nums)


def read(A,B,a,b,n,bits):
    """Reject malformed codes, nonreduced slopes and inapplicable prices."""
    if type(bits) is not str or not bits or set(bits)-{'0','1'}:
        return None
    offset=1
    fields=[]
    for _ in range(4):
        split=bits.find('0',offset)
        length=split-offset
        if length<=0:
            return None
        offset=split+1+length
        if offset>len(bits) or (length>1 and bits[split+1]=='0'):
            return None
        fields.append(int(bits[split+1:offset],2))
    if offset!=len(bits):
        return None
    for i,j in ((0,1),(2,3)):
        if fields[j]==0 or gcd(fields[i],fields[j])!=1:
            return None
    p=Price(bits[0]=='1',*fields)
    return p if verify(A,B,a,b,n,p) else None


def certify(A,B,a,b,n):
    """One short strict exclusion, or None if this family gives none."""
    p=find(A,B,a,b,n)
    return None if p is None else encode(A,B,a,b,n,p)
