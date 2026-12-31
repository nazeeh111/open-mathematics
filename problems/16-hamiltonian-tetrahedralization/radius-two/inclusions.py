"""Sufficient short profile invariant for the radius-two argument.

Run alongside components.py. Each profile is a lower bound. The named
rows test the induction directly without generating a closure.
"""
from components import *

def backward(s):
    return rot(s[0],mirror),s[2],s[1]

W=(Y-decode('01 0213 0214 0413 23 24 34'),empty,empty)
P=(Y-decode('02 14'),Y,empty)
Q=(Y-decode('0213 04 14 23'),Y,Y)
R=(Y-decode('03 14'),empty,empty)
S=(Y-decode('23'),empty,empty)
T=(Y-decode('24'),empty,empty)
types={'L':leaf,'W':W,'Q':Q,'P':P,'p':backward(P),'R':R,'r':backward(R),'S':S,'T':T,'t':backward(T)}

def cats(s):
    return ''.join(k for k in types if k not in 'LW' and all(a<=b for a,b in zip(types[k],s)))

def show():
    table=dict(zip('LWQPpRrSTt',['-WQ','WP*','*T*','*rr','PT*','rt*','PT*','t**','TP*','S**']))
    for k,s in types.items():
        print(k,' ',end='')
        for n,symbol in zip(X,table[k]):
            if n==Z and s==leaf:
                assert symbol=='-'
                print('-',end='   ')
                continue
            w=grow(leaf,n,s)
            answers=cats(w)
            if (s==leaf and n==A)or(s==W and n==Z):
                assert W[0]<=w[0] and symbol=='W'
                print('W',end='  ')
            else:
                assert answers
                if w[0]==Y:answers='*'
                assert symbol in answers
                print(answers,end='  ')
        print()
    for i,n,j in product(list(types)[1:],X,list(types)[1:]):
        q=C(types[i][0],n,types[j][0],tri)
        assert q==Y
    for k,(a,_,_) in types.items():
        for n in X:
            width=X.index(n)+(0 if k=='L' else 1 if k=='W'else 2)
            if width==0:continue
            assert XY(n,a,tri)==(A if width==1 else F)
    for k,(a,_,_) in types.items():
        for l,r in product(X,repeat=2):
            if k=='L' and l==r==Z:continue
            assert any(len(v)==1 and v[0][0]<2<=v[0][1]for v in XYX(l,a,r))
    for k,(a,_,_) in types.items():
        assert decode("0123")<=a
        if k!='L':assert a&decode('03 12')
    print('All inclusions passed.')
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions must be enabled')
    show()
