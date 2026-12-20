"""End-to-end check of input, profiles, receipts and independent rejection tests."""
from pathlib import Path
import subprocess as sp
import sys
from pool import batch, getroot, digest, HERE, compile_cpp, write_atomic
from check import check
from cover import mass, CATALOGUE

def controls(root):
    ver=root/('replay-'+digest(HERE/'replay.cpp')[:16])
    exe=compile_cpp(HERE/'replay.cpp',ver)
    cat=compile_cpp(CATALOGUE,root/('catalogue-'+digest(CATALOGUE)[:16]))
    p=batch(root,6,6)[0]
    words=p.with_suffix('.words')
    raw=words.read_bytes()
    rows=raw.splitlines(keepends=True)
    first=rows[0].split()
    assert len(rows)==8
    def fail(command, label, src=None):
        r=sp.run(command,input=src,capture_output=True)
        if r.returncode!=1:raise RuntimeError(label)
        print('Rejected', label, r.stderr.decode().strip(),flush=True)
    fail([cat,'6','6'],'duplicate representative',p.read_bytes()*2)
    fail([cat,'6','6'],'omitted representative',b'')
    def test(key,content):
        name=ver/('bad-'+key)
        write_atomic(name,content)
        fail([exe,p,name],key)
    test('missing', b''.join(rows[:-1]))
    test('extra', raw+rows[-1])
    test('order', b''.join(reversed(rows)))
    test('oversize',b' '.join(first[:4]+[b'27']+first[5:])+b'\n'+b''.join(rows[1:]))
    test('insufficient',b' '.join(first[:3]+[b'1',first[4]])+b'\n'+b''.join(rows[1:]))

def receipts(root,last):
    ver=root/('replay-'+digest(HERE/'replay.cpp')[:16])
    ans=[]
    for p in batch(root,6,last):
        record=(ver/(p.stem+'.ok')).read_bytes().splitlines()
        pin=[digest(p),digest(p.with_suffix('.words')),digest(ver/'replay')]
        if record[0].decode().split()!=pin:raise ValueError('receipt '+p.stem)
        ans.append(' '.join([p.stem,*record[1].decode().split(),*pin[:2]]))
    header='block inputs pieces triangles assignments words inputSHA256 wordsSHA256'
    dest=root/('coverage-%d.txt'%last)
    write_atomic(dest, ('\n'.join([header]+ans)+'\n').encode())
    print(dest,digest(dest))

if __name__=='__main__':
    root=getroot(sys.argv[1])
    last=int(sys.argv[2])
    mass(root,last)
    check(root,6,last,int(sys.argv[3]))
    controls(root)
    receipts(root,last)
