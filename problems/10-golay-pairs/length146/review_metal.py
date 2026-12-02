"""Test the production Metal arithmetic under Clang vector semantics and sanitizers."""
import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
from random import Random
import re
import subprocess
import tempfile

from review146 import LAST, crt_inverse_maps, decode, mul, read_table, reference_fiber

PRELUDE = r'''
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <limits>
using ulong = unsigned long;
using uint = unsigned int;
typedef ulong ulong2 __attribute__((ext_vector_type(2)));
static_assert(sizeof(ulong)==8 && sizeof(uint)==4);
inline ulong2 vec(ulong x,ulong y) { return {x,y}; }
inline ulong2 vec(ulong x) { return {x,x}; }
inline uint popcount(uint a) { return __builtin_popcount(a); }
inline uint clz(uint a) { return __builtin_clz(a); }
inline uint ctz(uint a) { return __builtin_ctz(a); }
inline uint reverse_bits(uint a) { return __builtin_bitreverse32(a); }
'''
MAIN = r'''
int main(int argc,char** argv) {
    if(argc!=2)return 2;
    std::array<B,4088> table;
    std::ifstream in(argv[1]);
    for(B& elem:table) {
        ulong hi,lo;
        if(!(in>>std::hex>>hi>>lo))return 3;
        elem=vec(lo,hi);
    }
    char action;
    while(std::cin>>action) {
        if(action=='p') {
            ulong al,ah,bl,bh; std::cin>>std::hex>>al>>ah>>bl>>bh;
            Pair p=mul73(vec(al,ah),vec(bl,bh));
            std::cout<<std::hex<<p.a.x<<' '<<p.a.y<<' '<<p.b.x<<' '<<p.b.y<<'\n';
        } else if(action=='f') {
            ulong idx;uint threshold;std::cin>>std::dec>>idx>>threshold;
            Out out{};fold(table.data(),idx,&out,threshold,0);
            std::cout<<std::dec<<out.dimension<<' '<<out.candidates<<'\n';
        } else return 4;
    }
}
'''


def emulate(kernel,crt,work):
    source=kernel.read_text()
    code=source.replace('#include <metal_stdlib>','').replace('using namespace metal;','')
    code=re.sub(r'\b(device|kernel)\s+', '', code)
    code=re.sub(r'\bconstant\s+', 'const ', code)
    code=code.replace('const const ','const ')
    code=re.sub(r'\[\[(buffer\(\d+\)|thread_position_in_grid)\]\]','',code)
    code=code.replace('B(', 'vec(')
    src=work/'emulated.cpp';binary=work/'emulated'
    src.write_text(PRELUDE+code+MAIN)
    subprocess.run(['clang++','-std=c++17','-O1','-fsanitize=address,undefined',
                    '-fno-sanitize-recover=all',str(src),'-o',str(binary)],check=True)
    rows=read_table(crt);crt_inverse_maps(rows)
    rng=Random(0x737570706c656d)
    inputs=[];expected=[]
    for _ in range(1024):
        a,b=rng.getrandbits(73),rng.getrandbits(73)
        inputs.append('p '+' '.join(f'{v:x}' for v in (a%(1<<64),a>>64,b%(1<<64),b>>64)))
        x=mul(a,b);l=x%2**73;h=x>>73
        expected.append(' '.join(f'{v:x}' for v in (l%2**64,l>>64,h%2**64,h>>64)))
    idx={0,1,255,256,510,511,512,LAST,LAST-1,13193539758}
    idx.update(rng.randrange(LAST+1) for _ in range(96))
    for key in sorted(idx):
        d,_=decode(key,rows)
        (ok,dim),hits=reference_fiber(d,rng)
        for threshold in (0,10):
            count=0 if not ok else (2**32-1 if dim>threshold else len(hits))
            inputs.append(f'f {key} {threshold}')
            expected.append(f'{dim if ok else dim+64} {count}')
    got=subprocess.check_output([str(binary),str(crt)],text=True,input='\n'.join(inputs)+'\n').splitlines()
    assert len(got)==len(expected)
    for k,(a,b) in enumerate(zip(got,expected)):
        assert a==b,(inputs[k],a,b)
    print(json.dumps(dict(kernel_sha256=sha256(kernel.read_bytes()).hexdigest(),
                          table_sha256=sha256(crt.read_bytes()).hexdigest(),
                          compiler=subprocess.check_output(['clang++','--version'],text=True).splitlines()[0],
                          products=1024,full_fibers=len(idx)),sort_keys=True))


if __name__=='__main__':
    if not __debug__:raise RuntimeError('Python assertions are required')
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('kernel',type=Path)
    cli.add_argument('table',type=Path)
    a=cli.parse_args()
    with tempfile.TemporaryDirectory(dir=Path(__file__).parent/'.run') as tmp:
        emulate(a.kernel,a.table,Path(tmp))
