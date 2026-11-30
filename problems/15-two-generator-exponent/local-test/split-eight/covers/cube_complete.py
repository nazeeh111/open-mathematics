"""Exhaust the five-fiber cubes at the original index; test all substitutions."""
from pathlib import Path
from cubes import Cube,C,I,bits,xor
from local_substitution import packed
import json
def main():
    cube=Cube();c=cube.c
    # Individual traces need not be symmetric. Their differences for a fixed
    # union, and all degree >=3 finite differences, are symmetric.
    deco=sum(bool(cube.red(c.eval(('deco',q,0,0)))) for q in c.order4)
    assert not deco
    print('order-four central decoration seeds tested',len(c.order4),'nonzero',deco,flush=True)
    vals=[];different=0;settings=0
    for mask in range(32):
        ref=None
        for q in cube.choices[mask]:
            v=cube.red(c.outtrace(cube.word(mask,q)));settings+=1
            if ref is None:ref=v
            elif ref!=v:different+=1
        vals.append(ref)
    high=[]
    for mask in range(32):
        if mask.bit_count()<3:continue
        examples=[i for i in range(32) if not i&~mask]
        if xor(vals[i] for i in examples):high.append(mask)
    print('fiber unions',len(vals),'admissible choices',settings,'alternative residual differences',different,
          'nonzero higher coefficients',high,flush=True)
    # Each basis element is an actual law, so changing the kernel generator
    # to a product of two translates gives another entire even law.
    records=json.loads((Path(__file__).parent/'valid-basis.json').read_text())
    xs=[c.eval(s) for s in records]
    A=c.lib.action82
    A.argtypes=[C.POINTER(C.c_uint64),C.POINTER(C.c_uint64),C.POINTER(C.c_uint64)]
    coeff=[(C.c_uint64*54).from_buffer_copy(x.to_bytes(432,'little')) for x in xs]
    count=0;extra={};test_count=0
    for g in c.rem:
        if g==0:continue
        H=packed([c.p[i]^c.p[c.mult(i,g)] for i in c.rem])
        for j,a in enumerate(coeff):
            out=(C.c_uint64*164)();A(H,a,out);v=0
            for k in range(81,-1,-1):v=(v<<(82-k))|((int(out[2*k])|int(out[2*k+1])<<64)>>k)
            residual=cube.red(v);test_count+=1
            if residual:
                count+=1;r=residual
                while r and r.bit_length() in extra:r^=extra[r.bit_length()]
                if r:extra[r.bit_length()]=r
        if test_count%(len(xs)*20)==0:print('substitution maps',test_count//len(xs),'nonzero residuals',count,'new rank',len(extra),flush=True)
    print('all distinct nontrivial basis substitution maps',test_count//len(xs),'laws per map',len(xs),
          'nonzero residuals',count,'additional rank',len(extra))
if __name__=='__main__':main()
