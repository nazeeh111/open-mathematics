"""Recheck selected release values and the analytic allowances using fractions."""
import runpy
from math import factorial
from fractions import Fraction as F
from pathlib import Path
root=Path(__file__).resolve().parent.parent
h=F(1,1800); delta=F(1,360); eta=F(1,2000); eps=F(1,10**48); e=F(2718,1000)
assert sum(F(1,factorial(j)) for j in range(7+1))>e
matrix=2*(44*delta)**24/factorial(24)+eps
sqerr=2**85*eps+F(23**2,2**85)
assert matrix<F(1,10**42) and sqerr<F(1,10**22)
print('Taylor',float(matrix),'exp',float(sqerr))
# Propagate intentionally weakened errors, including all integer floors.
def tiny(n):return F(1,10**n)
m=tiny(42)
ev=4*m*(23+22)+2*eps
assert ev<2*tiny(40) and 360*ev<tiny(36)
ed=44*tiny(36)+eps
ef=44*tiny(34)+eps
assert ed<tiny(34) and ef<tiny(32)
ew=4*m*(22001+44001*delta/2+eps)+delta*tiny(32)/2+2*eps
assert ew<2*tiny(35) and 360*ew<tiny(32)
el=tiny(32)+4*m*44001+eps
assert el<tiny(31)
edw=tiny(32)/2+2*eps+44*tiny(32)
eaf=44*tiny(32)+eps
assert edw<tiny(29) and eaf<tiny(29)
em2=44*(tiny(29)+tiny(32)/2+eps)+2*eps+22*delta*tiny(29)
assert em2<tiny(26)
ee=delta*tiny(29)/8+(tiny(32)+tiny(31))/8+(22*(2*tiny(31)+2*delta*tiny(32)+eps)+eps)/4+delta*(22*(2*tiny(29)+2*delta*tiny(26)+eps)+eps)
assert ee<tiny(23) and 360*ee+4*eps<tiny(20)
print('per step errors v, d, f, w, left, dw, af, m2, E',*[float(v) for v in (ev,ed,ef,ew,el,edw,eaf,em2,ee)])
L=F('.89454')
def bound(c):return sum(a*(i/e)**i for i,a in enumerate(c) if a)
assert bound([0,0,0,1])/6<1
assert bound([0,0,0,20,10,1])/12<10
assert bound([0,0,36,31,12,F(5,2),F(1,6)])<200
assert 4-F(49,6)/e>F('.89')
assert 10*L+F('.188')<10
# If eta <= u <= 1, min(1,(u+eta)^3) <= 8u^3 <= 8u.
assert eta**2 < F('.000005')*F('.89')
assert 10*eta**2 < F('.001')*F('.89')
assert F('.894545')*(1-eta**4/120)>L
assert F('.188')*(1-eta**4/120)>F('.187')+L*eta**4/12
assert 66*h<F(1,2) and 3*(1-22*h)>1
assert F('.187')*F('.89')>(100+200*L)*h and 1>100*h
assert 60*L*F('1.117875')-F('59.984012')-F('11.32')*h-F('.0002')>F('.008')
c=runpy.run_path(str(root/'lower.py'))
c['verify_reward']()
steps=[c['matrices'](r) for r in c['rates']]
U=c['U']; D=c['D']; guard=10**28
for u in [0,5000,53285,10000000,48080000,80940000,216504273,220000000]:
 v,w,err=c['tests'](u,steps)
 if not u:
  assert v==w==err==0
  continue
 assert (err+guard)*U<=100*D*min(u,U)
 y=c['exp_low'](u,U)
 b=4*D-c['deficit'](u,U,y)//(6*U**3)
 t=u**5*(y+10**26)//(12*U**5)+1
 assert (v-guard)*10**9>=894545000*b
 assert (w-guard)*10**9>=894540000*t+188000000*b
 print('x',u/U,'v/B floor',(v-guard)*10**9//b,'correction floor',((w-guard)*10**9-894540000*t)//b)
 if u==22*U:
  print('saturation excess',v-4*D*894545//10**6,w-D)
  assert (v-guard)*10**6>=4*D*894545 and w-guard>D
print('passed')
