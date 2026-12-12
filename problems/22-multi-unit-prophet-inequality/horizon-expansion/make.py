# Only to find a trial shape. The verifier uses the integer table.
from math import exp, sqrt
G=64
U=1<<42
def law(k,mu=1.53,s=.83,shift=.7,bias=.3,r=7):
    a=sqrt(k)
    t=.5-bias/a
    def cost(y):return t*exp(-.5*((y+mu)/s)**2)+(1-t)*exp(-.5*((y-mu)/s)**2)
    data=[(max(0,round(G*(k+shift+j*a/r))),cost(j/r)) for j in range(-5*r,5*r+1)]
    x=sorted({q for q,w in data}|{0})
    total=sum(w for q,w in data)
    h=[round(U*sum(w*(1. if q<=u else u/q) for q,w in data)/total) for u in x]
    return x,h
if __name__=='__main__':
 for k in range(1,576):
    x,h=law(k)
    T=1000+32*k
    print(k,T,len(x),*[i for pair in zip(x,h) for i in pair])
