"""Independent direct-lag controls for the folded two-interval signing calculation."""
from two_intervals import selectors
from two_interval_signs import symbolic
from two_interval_rigidity import exact_signs, HINTS
from signs_mod8 import classify


def direct(k,y):
    m=4*k*y+1
    s,t=selectors(m,y)
    u,v=s&~t,s&t
    piv={}
    for lag in range(1,s.bit_length()):
        e=(u&(u>>lag))|(v&(v>>lag))
        assert e.bit_count()%2==0
        row=((e^(e<<lag))<<1)|(e.bit_count()//2%2)
        while row>1 and row.bit_length() in piv:
            row^=piv[row.bit_length()]
        if row==1:return None
        if row:piv[row.bit_length()]=row
    return m-len(piv)

if __name__=='__main__':
    count=passed=0
    for k in range(1,7):
        cycle=symbolic(k,500)
        accepted=set(cycle['small']+cycle['accepted'])
        first,period=cycle['first_y'],cycle['period']
        gaps=set(range(3,34,2))|{37,41}
        for y in sorted(gaps):
            dim=direct(k,y)
            rep=y if y<first else first+(y-first)%period
            assert (dim is not None)==(rep in accepted),(k,y)
            if dim is not None:
                m=4*k*y+1;s,t=selectors(m,y)
                d,size,rows=exact_signs(k,y,HINTS[k][2])
                assert d==dim and size==1<<dim and rows is None
                status,_=classify(2*m,s,t,20)
                assert status in ('mod8','exact')
                passed+=1
            count+=1
    print(count,'direct affine-system controls;',passed,'exact or mod-eight rechecks')
