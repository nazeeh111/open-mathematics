"""Replay a certificate in all 131328 raw coordinates, without elimination."""
import json
from pathlib import Path
from collections import Counter
from search import setup,I,table

def main():
 _,bad,_,r,tau=setup();bad=set(bad)
 C=[I]
 for _ in range(4):C.append(table[C[-1]][22])
 H=set(C)|{table[r][u] for u in C}
 def orbit(a,h,i):
  ans=[]
  for _ in range(4):
   ans.append(i);i=(a^table[h][i%256])+256*((i//256)^int(h not in C))
  return ans
 def terms(tag,a,h,i,j):
  first=orbit(a,h,i)
  if tag=='comm':return [(min(k,l),max(k,l),2) for k,l in zip(first,orbit(a,h,j)) if k!=l]
  if tag=='shear':return [(min(k,j),max(k,j),2) for k in first if k!=j]
  assert tag in ('one','two','pair')
  second=orbit(a,h,j)
  word=first if tag=='one' else [x for k in first for x in (k,k)] if tag=='two' else [x for pair in zip(first,second) for x in pair]
  out=[]
  for t,k in enumerate(word):
   out.append((k,k,1))
   for l in word[:t]:
    if k!=l:out.append((min(k,l),max(k,l),1 if l<k else -1))
  return out
 result=Counter()
 cert=json.loads(Path(__file__).with_name('certificate.json').read_text())
 for weight,tag,a,h,i,j in cert:
  assert (a,h) in bad and 0<=i<512 and 0<=j<512
  for p,q,s in terms(tag,a,h,i,j):
   for _ in range(5):
    result[min(p,q),max(p,q)]+=weight*s*(1 if p<=q else -1)
    p,q=tau[p],tau[q]
 for p,q,s in terms('one',I,I,0,0):result[p,q]-=s
 assert all(v%4==0 for v in result.values())
 print('Raw-coordinate replay passes:',len(cert),'certificate terms, five symmetry translates each.')
if __name__=='__main__':main()
