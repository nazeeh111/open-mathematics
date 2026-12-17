"""Independent count by pushing multiplicities backwards to the empty word.

After cubes.py has established the geometry, this program needs only the
count files and their product choices. Products below length 700 are read as instructions,
without assuming they are of maximum size.
"""
import hashlib
import json
from pathlib import Path

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")

base=Path(__file__).resolve().parents[1]/'data'


def load(name):
    return json.loads((base/(name+'.json')).read_bytes())


def check():
    old=load('verified')
    s=load('direct')['result']
    other=load('templates')['result']
    recorded=load('finite')
    t=other['renewal']
    # A partial word consumes exactly d minus its number of free letters.
    terms={350-int(k):int(v) for k,v in t['coefficients'].items()}
    assert all(0<x<=350 and x%5==0 and m>0 for x,m in terms.items())
    previous={350-int(k):int(v) for k,v in s['renewal']['coefficients'].items()}
    assert all(0<x<=350 and x%5==0 and m>0 for x,m in previous.items())
    alphabet={5:367,350:int(s['M'])}
    for name,(J,Q) in old['side_counts'].items():
        if name.isdigit():
            alphabet[int(name)*5]=J
    for d,w in s['fillers'].items():
        assert alphabet.setdefault(int(d),int(w))==int(w)
    instructions=recorded['first_choices']
    assert len(instructions)==139
    decisions=recorded['families']
    assert len(decisions)==8400-139 and set(decisions)<={'0','1'}

    inside=load('interior')['result']
    deeper={350-int(k):int(v) for k,v in inside['coefficients'].items()}
    assert all(0<x<=350 and x%5==0 and m>0 for x,m in deeper.items())
    def reduce(n,levels=(previous,terms)):
        # Only the most recent 350 locations can still be reached.
        active={n:1}
        for d in range(n,0,-5):
            factor=active.pop(d,0)
            if not factor:
                continue
            j=-int(decisions[d//5-140]) if d>=700 else instructions[d//5-1]
            assert type(j) is int and -len(levels)<j and 5*j<=d
            if j>0:
                options={5*j:alphabet[5*j]}
            else:
                assert d>=350
                options=levels[-j]
            for k,m in options.items():
                active[d-k]=active.get(d-k,0)+factor*m
        assert set(active)=={0}
        return active[0]

    assert recorded['dimension']==42000
    assert reduce(350)==int(s['M'])
    v=reduce(700)
    assert str(v)==recorded['size700'] and v>int(s['M'])**2>int(old['M'])
    assert 10**4200*v < 3258841**700
    raw=bytes.fromhex(recorded['M_hex'])
    z=int.from_bytes(raw,'big')
    assert raw[0] and hashlib.sha256(raw).hexdigest()==recorded['sha256']
    assert z.bit_length()==recorded['bits'] and reduce(42000)==z
    assert z>v**60 and 3258841**42000 < z*10**252000
    # The 10^33-letter construction uses pure 367-powers for its starts.
    a,b=map(int,(t['numerator'],t['scale']))
    N,L,E=map(int,(t['dimension'],t['L'],t['blocks']))
    assert N==5*E==10**33 and L>0
    assert 367*b**5<=a**5 and E*(367*b**5)**70 >= (L+70)*a**350
    assert L*sum(m*b**k*a**(350-k) for k,m in terms.items()) >= (L+70)*a**350
    # A much smaller rational separates these two finite codes.
    assert a*10**7>32588414*b and 32588414**42000 > z*10**294000
    print('PASS',recorded['bits'],'bits, length 42000, SHA-256',recorded['sha256'])

    recorded=load('extended')
    instructions,decisions=recorded['first_choices'],recorded['families']
    assert len(instructions)==139 and len(decisions)==8400-139 and set(decisions)<={'0','1','2'}
    assert recorded['dimension']==42000 and recorded['crossing']['dimension']==7000
    rules=(previous,terms,deeper)
    assert reduce(350,rules)==int(s['M'])
    w=reduce(700,rules)
    assert str(w)==recorded['size700'] and w>v
    x=reduce(7000,rules)
    assert hex(x)[2:]==recorded['crossing']['M_hex'] and x>w**10
    raw=bytes.fromhex(recorded['M_hex'])
    m=int.from_bytes(raw,'big')
    assert raw[0] and hashlib.sha256(raw).hexdigest()==recorded['sha256']
    assert m.bit_length()==recorded['bits'] and reduce(42000,rules)==m
    assert m>z and m>x**6
    assert 10**49000*x>32588415**7000
    assert int(t['lower'].replace('.',''))+1 < 32588415*10**29
    assert 32588434**42000 < m*10**294000 < 32588435**42000
    assert 32588435*10**23<int(inside['numerator'])
    print('PASS',x.bit_length(),'bits at 7000 and',m.bit_length(),'bits at 42000',recorded['sha256'])


    final=load('forest')['result']
    last={350-int(k):int(v) for k,v in final['coefficients'].items()}
    assert len(last)==35 and all(0<x<=350 and x%5==0 and y>0 for x,y in last.items())
    recorded=load('split')
    instructions,decisions=recorded['first_choices'],recorded['families']
    assert len(instructions)==139 and len(decisions)==8400-139 and set(decisions)<={'0','1','2','3'}
    assert recorded['dimension']==42000
    rules=(previous,terms,deeper,last)
    f=reduce(700,rules)
    assert f==int(recorded['size700']) and f>=w
    raw=bytes.fromhex(recorded['M_hex'])
    value=int.from_bytes(raw,'big')
    assert raw[0] and hashlib.sha256(raw).hexdigest()==recorded['sha256']
    assert value.bit_length()==recorded['bits'] and reduce(42000,rules)==value
    assert value>m and value>f**60
    print('PASS split',value.bit_length(),'bits at 42000',recorded['sha256'])


if __name__=='__main__':
    check()
