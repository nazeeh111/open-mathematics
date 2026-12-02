"""Finite-state sign-parity test for a fixed k and all odd gaps y at m=4ky+1."""
from collections import defaultdict
from two_intervals import selectors


def templates(k,y):
    """Coefficients of the lag-lag+2 equations, grouped by folded residue radius."""
    assert y>=3 and y%2
    m=4*k*y+1; limit=(4*k+1)*y; width=2*(4*k+2)
    s,t=selectors(m,y)
    layers=[[] for _ in range(y//2+1)]
    def coordinates(i):
        j,res=divmod(i,y)
        return (res,2*j) if res<=y//2 else (y-res,2*(j+1)+1)
    for mask in (s&t,s&~t):
        assert mask.bit_length()<=limit+1
    masks=(s&t,s&~t)
    def bit(mask,i):
        return int(i>=0 and bool((mask>>i)&1))
    boundaries=[[(j,bit(mask,j)-bit(mask,j+2)) for j in range(-2,limit+1) if bit(mask,j)!=bit(mask,j+2)] for mask in masks]
    for lag in range(1,limit+1):
        r,_=coordinates(lag);row=total=0
        for mask,changes in zip(masks,boundaries):
            for j,delta in changes:
                a=j-lag; b=j+lag+2
                if bit(mask,a):
                    rho,col=coordinates(a)
                    assert abs(rho-r)<=2
                    row ^= 1<<(1+(2+rho-r)*width+col)
                    total+=delta
                if bit(mask,b):
                    rho,col=coordinates(b)
                    assert abs(rho-r)<=2
                    row ^= 1<<(1+(2+rho-r)*width+col)
        assert total%2==0
        layers[r].append(row^(total//2%2))
    return tuple(tuple(sorted(set(layer)-{0})) for layer in layers)


def step(k, state, rows):
    """Eliminate the oldest radius, then canonically reduce the projected equations."""
    if state is None:return None
    width=2*(4*k+2)
    piv={}
    for row in (*state,*rows):
        while row>1:
            v=row & ~1; first=v&-v
            if first not in piv:
                piv[first]=row
                break
            row^=piv[first]
        if row==1:return None
    kept=sorted((key for key in piv if key>=1<<(width+1)),reverse=True)
    # Reduce from the largest pivot down; every retained row uses only live columns.
    for index,key in enumerate(kept):
        for prior in kept[index+1:]:
            if piv[prior]&key:piv[prior]^=piv[key]
    return tuple((piv[key]&1)|((piv[key]>>width)&~1) for key in kept)


def symbolic(k,max_states):
    # y=31 and 33 supply both terminal parities and both middle templates.
    a,b=templates(k,31),templates(k,33)
    assert a[:3]==b[:3] and a[3:5]==b[3:5]
    start=()
    for layer in a[:3]:start=step(k,start,layer)
    middle={1:a[3],0:a[4]}
    end={1:a[-3:],0:b[-3:]}
    for y in range(13,42,2):
        d=y//2
        assert templates(k,y)==(*a[:3],*(middle[r%2] for r in range(3,d-2)),*end[d%2])
    small=[]
    for y in range(3,13,2):
        state=()
        for layer in templates(k,y):state=step(k,state,layer)
        if state is not None:small.append(y)
    state=start
    seen={};passes=[]
    # After consuming r=3, the instance at y=13 has precisely its tail left.
    for r in range(3,max_states+3):
        state=step(k,state,middle[r%2])
        key=r%2,state
        if key in seen:
            return dict(k=k,small=small,first_y=2*(seen[key]+3)+1,
                        period=2*(r-seen[key]),accepted=passes)
        seen[key]=r
        d=r+3;last=state
        for tail in end[d%2]:last=step(k,last,tail)
        if last is not None:passes.append(2*d+1)
    raise RuntimeError(f'no repeated affine state within {max_states} steps')


if __name__=='__main__':
    import argparse,json
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('k',nargs='+',type=int)
    cli.add_argument('--max-states',type=int,default=500)
    a=cli.parse_args()
    for k in a.k:print(json.dumps(symbolic(k,a.max_states)),flush=True)
