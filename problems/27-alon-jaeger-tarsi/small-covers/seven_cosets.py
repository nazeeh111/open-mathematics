from itertools import combinations,product
from collections import Counter
# Projective normalization sends the three doubled directions to 0,infinity,1.
# Enumerate all remaining singleton slopes.
for slope in (2,3,4):
 a=(1,1,0,0,1,1,1);b=(0,0,1,1,1,1,slope)
 def key(w):
  u,v=w[0],w[2]
  return tuple((x-u*y-v*z)%5 for x,y,z in zip(w,a,b))
 low=set();nums=Counter()
 for wt in range(4):
  for supp in combinations(range(7),wt):
   for val in product(range(1,5),repeat=wt):
    w=[0]*7
    for i,x in zip(supp,val):w[i]=x
    k=key(w)
    if wt<3:low.add(k)
    elif k not in low:nums[k]+=1
 counts=Counter(nums.values())
 if counts != {1:1080,2:472,3:32}:
  raise ValueError("Unexpected coset multiplicities")
 print(slope,counts)
