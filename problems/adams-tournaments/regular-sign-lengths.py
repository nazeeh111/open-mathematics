"""Exact edge-summed changes at fixed lengths in regular carousel tournaments."""
from itertools import product,permutations
from math import comb

def patterns(k):
    result=[]
    words=list(permutations(range(k)))
    for p in product(range(2),repeat=k):
        def arc(i,j):
            return (i<j)==(p[i]==p[j])
        H=C=0
        for w in words:
            if all(arc(i,j) for i,j in zip(w,w[1:])):
                H+=1;C+=arc(w[-1],w[0])
        shift=k-p[-1]-sum(x>=y for x,y in zip(p,p[1:]))
        result.append((shift,H-2*C))
    return result

def poly(k):
    weights=patterns(k)
    def value(d):return sum((comb(d+s,k) if d+s>=k else 0)*v for s,v in weights)
    # Coefficients in binomial(d,j).
    vals=[value(d)for d in range(k+1)];coeff=[]
    while vals:
        coeff.append(vals[0]);vals=[b-a for a,b in zip(vals,vals[1:])]
    return value,coeff
def main():
    for k in range(3,8):
        value,coeff=poly(k);pos=next((2*d+1 for d in range((k+1)//2,1001)if value(d)>0),None)
        print(k,coeff,'first positive order <=2001',pos,'value',None if pos==None else value((pos-1)//2))
if __name__=='__main__':main()
