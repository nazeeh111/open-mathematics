import csv,sys
from predict import green,spin_resolvent
out=csv.writer(sys.stdout,lineterminator='\n')
out.writerow('k case green spin Rw R1 walk_pred spin_pred mixed_pred'.split())
for k in (9,11,13,15,17,19):
    for c in ('full','B','P'):
        g=green(k,c);i=spin_resolvent(k,c)
        if c=='full':G,I=g,i
        w=g/G;t=i/I
        out.writerow([k,c,g,i,w,t,w**.625,t**1.25,w**.25*t**.75])
        sys.stdout.flush()
