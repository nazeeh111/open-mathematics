import csv,numpy as np,math
from strip_forecast import profiles
e=0.
for r in csv.DictReader(open('results/level_kernels.csv')):
 h=int(r['height'])
 if h not in [1,2,3,5,9,14,16,26,32,38,42,64,75,96,128]:continue
 t,g,s=profiles(h,1<<(350*h).bit_length())
 z=np.where(t==0,1.,2.)
 v=z@(g**.25*s**.75)
 e=max(e,abs(v/float(r['blend'])-1))
print('Independent transfer of two walk profiles, largest relative difference',e)
assert e<1e-9
f=list(csv.DictReader(open('results/level_forecasts.csv')))
for n in [32,64,128]:
 q=[r for r in f if int(r['height'])==n]
 assert len(q)==(n-1)*(n-2)//2
 assert len({(r['lower'],r['upper']) for r in q})==len(q)
 print(n,len(q),math.fsum(float(r['blend']) for r in q if int(r['lower'])<=n//4 and int(r['upper'])>=3*n//4))
