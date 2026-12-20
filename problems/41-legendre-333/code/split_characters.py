"""Character triples in the index-six construction over the field of 1999 elements."""
from hashlib import sha256
import json
from math import comb
from pathlib import Path
from symmetric_check import brackets

if not __debug__:
    raise SystemExit('Run without optimization.')

E=Path(__file__).resolve().parents[1]/'evidence'
BOOK='4ca939c0be1654f9fa7103ab36e2ea7dfdcba82f6ea7d6845ce67378b8ddddf1'
PROGRAMS=('split_characters','check_split_characters')

def jobs():
    for a in range(6):
        for j in range(0,1998,100):yield a,j,min(1998,j+100)


def read():
    data=(E/'split-characters.json').read_bytes()
    assert sha256(data).hexdigest()==BOOK
    return json.loads(data)


def validate(key,record):
    main,x,y,h,g=record
    assert len(main)==12 and len(x)==len(y)==166
    assert all(type(t)==int and t>=0 for t in main+x+y)
    assert main[8]==sum((128<<j)*main[j]for j in range(4))
    assert main[8]>=main[9]>=main[10]==sum(x)==sum(y)
    assert main[11]==0 and all(main[j+4]<=666*main[j]for j in range(4))
    for counts,digest in ((x,h),(y,g)):
        header='range '+' '.join(map(str,(*key,*main)))+'\n'
        result=(header+' '.join(map(str,counts))+'\n').encode()
        assert sha256(result).hexdigest()==digest
        yield result


def control(state):
    witness=json.loads((E/'circle.json').read_bytes())['cases'][0]['row']
    assert len(witness)==333 and witness.count('-')==166
    f=state.folder/'split-control.in'
    f.write_bytes((E/'cosines.txt').read_bytes().strip()+b'\n'+witness.encode()+
                  b'\n'+b'-'*166+b'+'*167+b'\n')
    for name in PROGRAMS:
        state.job(name+'-control',[state.compile(name),'control'],stdin=f,out=b'0\n1\n')


def verify(state=None,subset=None):
    assert len({pow(3,i,1999)for i in range(1998)})==1998
    assert 3**6==729
    _,co=brackets(E/'cosines.txt')
    assert len(co)==333
    assert (12924000-332)**2>167*10**12
    assert (25847000-471)**2>668*10**12 and 471**2>2*333**2
    if state is not None:control(state)
    values=read()
    for j,(key,record)in enumerate(zip(jobs(),values,strict=True)):
        for name,out in zip(PROGRAMS,validate(key,record),strict=True):
            if state is not None and (subset is None or j in subset):
                state.job(name+'-'+str(j),[state.compile(name),*key],
                          stdin=E/'cosines.txt',out=out)
    total=list(map(sum,zip(*(r[0]for r in values))))
    for z in range(4):
        count=comb(333,z)*comb(1665,3-z)
        translate=(555,0,0,111)[z]
        reflect=(832,832,166,166)[z]
        assert total[4+z]==count
        assert 666*total[z]==count+2*translate+333*reflect
    assert sum(total[:4])==1994006 and total[8:]==[405322624,12310409,5885919,0]
    print('Boolean functions of three characters',total)


if __name__=='__main__':verify()
