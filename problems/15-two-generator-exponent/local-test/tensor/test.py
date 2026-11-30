"""Exact noncommutative truncated tensor algebra test over F2, degrees 1--4."""
import json,sys
from collections import deque
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent.parent))
from sylow import I,table,rank_two,MUL
width=[0,8,64,512,4096];off=[0,0,8,72,584];mask=[(1<<w)-1 for w in width]
def grade(x,d):return (x>>off[d])&mask[d]
def times(x,y):
    out=0
    for s in (1,2,3):
        xs=grade(x,s)
        if not xs:continue
        for t in range(1,5-s):
            yt=grade(y,t)
            if not yt:continue
            a=xs
            while a:
                l=a&-a;a^=l
                out^=yt<<(off[s+t]+(l.bit_length()-1)*width[t])
    return out
def bracket(x,y):return times(x,y)^times(y,x)
def fourth(x):p=times(x,x);return times(p,p)
def monomial(word):
    if len(word)==1:return 1<<word[0]
    i=0
    for j in word:i=8*i+j
    return 1<<(off[len(word)]+i)
def image(word,h):
    v=table[h][1<<word[0]]
    for j in word[1:]:v=times(v,table[h][1<<j])
    return v
def raw(spec):
    h,v,aw,bw=spec
    # v in grade one; word lists encode additional individual grade-two or
    # grade-three terms. Compute the actual fourth-power relation directly.
    u=v;hu=table[h][v]
    for w in aw+bw:
        u^=monomial(w);hu^=image(w,h)
    d=u^hu^times(u,hu)
    return times(d,d)
def evaluate(row):
    spec,left,right=row;r=0
    for s in spec:r^=raw(s)
    for x in reversed(left):r=times(1<<x,r)
    for x in right:r=times(r,1<<x)
    return r
def decorated(spec,left=(),right=()):return spec,left,right
path=Path(__file__).with_name('witness.json')
def replay(data):
    result=fourth(I)
    for row in data:result^=evaluate(row)
    assert result==0
    print('Verified zero residual in 4680 binary word coefficients:',len(data),'rows',flush=True)
def run():
    binary='--binary' in sys.argv
    inds=(0,2,4,6) if binary else tuple(range(8))
    vectors=[v for v in range(256) if not v & ~sum(1<<j for j in inds)]
    units={}; specs=[]; qt=deque();wlist=[1<<j for j in inds];target=fourth(I)
    def reduce(v):
        r=0
        while v and (p:=units.get(v.bit_length())) is not None:
            v^=p[0];r^=p[1]
        return v,r
    def admit(v,src):
        while True:
            w,r=reduce(v)
            if w:
                r^=1<<len(specs);specs.append(src); units[w.bit_length()]=w,r
                if grade(v,1) or grade(v,2) or grade(v,3):
                    s,l,rr=src
                    for i,a in zip(inds,wlist):
                        qt.append((times(a,v),(s,(i,)+tuple(l),rr)))
                        qt.append((times(v,a),(s,l,tuple(rr)+(i,))))
            if not qt:break
            v,src=qt.popleft()
    def check(msg):
        print(msg,'rank',len(units),flush=True)
        w,r=reduce(target)
        if w:return
        data=[s for i,s in enumerate(specs) if (r>>i)&1]
        replay(data);path.write_text(json.dumps(data,separators=(',',':'))+'\n')
        raise SystemExit
    # Singular base matrices: impose their literal fourth-power relations.
    for v in vectors:
        if not rank_two(v):admit(fourth(v),([(I,v,[],[])],(),()))
    assert all(raw((I,v,[],[]))==fourth(v) for v in range(256))
    hs=[h for h in range(256) if h!=I and table[h][h]==I]
    assert len(hs)==15
    if binary:hs=[h for h in hs if h in vectors]
    W2=[(i,j) for i in inds for j in inds]
    W3=[(i,j,k) for i in inds for j in inds for k in inds]
    for h in hs:
        # Actual path powers, using all v automatically expands every mixed
        # polarization in v. Additional terms in the square are quadratic
        # in a, linear in b, and contain no ab mixed terms.
        for v in vectors:
            s=(h,v,[],[]);admit(raw(s),([s],(),()))
        check(('base words',h))
        A=[(monomial(w)^image(w,h),w) for w in W2]
        for i,(a,w) in enumerate(A):
            if not a:continue
            s=(h,0,[w],[]);admit(times(a,a),([s],(),()))
            for b,z in A[:i]:
                if b:
                    src=[(h,0,[w,z],[]),(h,0,[w],[]),(h,0,[z],[])]
                    admit(bracket(a,b),(src,(),()))
        check(('two-letter polarizations',h))
        # Dependence on v has degree at most two after subtracting r0 and
        # the pure square, so vectors of binary weight at most two suffice.
        for v in vectors:
            if v.bit_count() not in (1,2):continue
            hv=table[h][v];d=v^hv;b0=times(v,hv)
            for a,w in A:
                m=monomial(w);hm=image(w,h)
                r=bracket(d,a)^bracket(b0,a)^bracket(d,times(v,hm)^times(m,hv))
                src=[(h,v,[w],[]),(h,v,[],[]),(h,0,[w],[])]
                admit(r,(src,(),()))
        check(('mixed two-letter terms',h))
        for v in wlist:
            d=v^table[h][v]
            if d:
                for w in W3:
                    r=bracket(d,monomial(w)^image(w,h))
                    src=[(h,v,[],[w]),(h,v,[],[])]
                    admit(r,(src,(),()))
        check(('all terms',h))
    print('Target fourth power survives all tested relations.')
if __name__=='__main__':
    if sys.argv[1]=='verify':replay(json.loads(path.read_text()))
    else:run()
