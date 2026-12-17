"""A finite improvement with a materialized integer in 42,000 coordinates.

All decisions below are made by integer inequalities. The short terminal
products may use the same checked words as the direct filling. The other
construction, at length 10^33, needs only powers of the 367-word seed for
its initial range.
"""
from hashlib import sha256
from verify import DATA, read, check
from renewal import BLOCKS


def resources(result, sides):
    return {1:367,**{int(k):pair[0] for k,pair in sides.items() if ',' not in k},
            16:int(result['fillers']['80']),35:int(result['fillers']['175']),
            70:int(result['M'])}


def begin(result, sides, n, restart, interior=None, forest=None):
    """Return cardinalities and choices for every length up to n blocks.

    Zero applies the direct family's recurrence, -1 applies the second
    recurrence, -2 the family with free positions inside tokens,
    and -3 the split family.
    A positive j takes a j-block factor and a shorter code.
    """
    check(type(n) is int and n>=0,'number of blocks')
    available=resources(result,sides)
    choices_of_template=[{int(h)//5:int(v) for h,v in t['renewal']['coefficients'].items()}
                         for t in (result,restart)]
    if interior is not None:
        choices_of_template.append({int(h)//5:int(v) for h,v in interior['coefficients'].items()})
    if forest is not None:
        check(interior is not None,'split schedule requires all preceding families')
        choices_of_template.append({int(h)//5:int(v) for h,v in forest['coefficients'].items()})
    sizes,choices=[1],[None]
    for i in range(1,n+1):
        opts=[]
        if i < 2*BLOCKS:
            opts.extend((s*sizes[i-j],j) for j,s in available.items() if j<=i)
        if i >= BLOCKS:
            for z,coef in enumerate(choices_of_template):
                opts.append((sum(v*sizes[i-BLOCKS+h] for h,v in coef.items()),-z))
        value,label=max(opts)
        sizes.append(value)
        choices.append(label)
    return sizes,choices


def record(result, base, restart, n=8400):
    check(n%140==0 and n>=140,'integral powers')
    sizes,choices=begin(result,base['side_counts'],n,restart)
    m=int(result['M'])
    q=sizes[140]
    check(sizes[70]==m and q>m*m>int(base['M']),'direct improvements')
    z=sizes[n]
    # Cancelling the common positive exponent makes this exact comparison cheap.
    check(z>q**(n//140),'cross powers for 42,000 and 700')
    check(z*10**(30*n)>3258841**(5*n),'six-place lower endpoint')
    data=z.to_bytes((z.bit_length()+7)//8,'big')
    return dict(dimension=5*n, bits=z.bit_length(), M_hex=data.hex(),
                sha256=sha256(data).hexdigest(), size700=str(q),
                first_choices=choices[1:140],
                families=''.join(str(-i) for i in choices[140:]))


def extended(result, base, restart, interior, n=8400):
    """Maximize over all three recursions. Bracket the earlier root to
    locate the first improvement along this specific finite sequence.
    """
    check(n==8400,'materialized endpoint')
    sizes,choices=begin(result,base['side_counts'],n,restart,interior)
    x=int(restart['renewal']['lower'].replace('.',''))
    unit=10**36
    scale=10**54
    lo=hi=scale
    numerator,denominator=x**5,unit**5
    upper=(x+1)**5
    first=None
    for i,v in enumerate(sizes[1:],1):
        lo=lo*numerator//denominator
        hi=(hi*upper+denominator-1)//denominator
        if v*scale>hi:
            first=i
            break
        check(v*scale<lo,'ambiguous comparison in finite sequence')
    check(first is not None,'no higher rate')
    word=sizes[n]
    check(word>int(read(DATA/'finite.json')['M_hex'],16),'improved finite endpoint')
    raw=word.to_bytes((word.bit_length()+7)//8,'big')
    return dict(dimension=n*5, bits=word.bit_length(), M_hex=raw.hex(),
                sha256=sha256(raw).hexdigest(), size700=str(sizes[140]),
                crossing=dict(dimension=first*5,M_hex=hex(sizes[first])[2:]),
                first_choices=choices[1:140],
                families=''.join(str(-i) for i in choices[140:]))


def split(n=8400):
    """Exact size and policy with the split family available as well."""
    check(n==8400,'materialized length')
    inputs=[read(DATA/(name+'.json'))['result'] for name in
            ('direct','templates','interior','forest')]
    direct, restart, interior, forest=inputs
    sizes,choices=begin(direct,read(DATA/'verified.json')['side_counts'],n,
                        restart,interior,forest)
    old=read(DATA/'extended.json')
    check(sizes[140]>=int(old['size700']) and sizes[n]>int(old['M_hex'],16),
          'previous finite counts')
    check(sizes[n]>sizes[140]**60,'improvement on 700 coordinates')
    def record(i):
        v=sizes[i]
        data=v.to_bytes((v.bit_length()+7)//8,'big')
        return dict(dimension=5*i,bits=v.bit_length(),sha256=sha256(data).hexdigest(),
                    M_hex=data.hex())
    return dict(**record(n),size700=str(sizes[140]),first_choices=choices[1:140],
                families=''.join(str(-i) for i in choices[140:]))


if __name__=='__main__':
    result=read(DATA/'direct.json')['result']
    out=record(result,read(DATA/'verified.json'),read(DATA/'templates.json')['result'])
    check(out==read(DATA/'finite.json'),'finite certificate')
    print(out['dimension'],out['bits'],out['sha256'])
    print('length 700',out['size700'])
    new=extended(result,read(DATA/'verified.json'),read(DATA/'templates.json')['result'],
                 read(DATA/'interior.json')['result'])
    check(new==read(DATA/'extended.json'),'extended certificate')
    print('extended',new['dimension'],new['bits'],new['sha256'])
    print('first crossing in this sequence',new['crossing']['dimension'])
    last=split()
    check(last==read(DATA/'split.json'),'split certificate')
    print('split',last['dimension'],last['bits'],last['sha256'])
