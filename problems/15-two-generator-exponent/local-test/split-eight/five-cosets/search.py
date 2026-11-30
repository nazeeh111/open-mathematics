"""Exact Z/4 search on 512 Q/C5 points, using an order-five coinvariant."""
import sys,json,argparse
from pathlib import Path
from collections import Counter
from random import Random
sys.path.insert(0,str(Path(__file__).resolve().parents[2]))
from sylow import I,table,rank_two,MUL
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'affine256'))
import affine
from affine import Basis,add

def setup(averaged=False):
 C=[I]
 for _ in range(4):C.append(table[C[-1]][22])
 S=[h for h in range(256) if MUL[h&3][h>>6]^MUL[(h>>2)&3][(h>>4)&3]==1]
 def inverse(h):return next(k for k in S if table[h][k]==I)
 H=[h for h in S if {table[table[h][u]][inverse(h)] for u in C}==set(C)]
 assert len(H)==10
 r=next(h for h in H if h not in C)
 assert table[r][r]==I
 parity={h:int(h not in C) for h in H}
 def act(a,h,i):return (a^table[h][i%256])+256*((i//256)^parity[h])
 tau=[table[table[22][i%256]][inverse(22)]+256*(i//256) for i in range(512)]
 symmetries=[]
 for u in C:
  for v in C:
   if averaged or v==next(w for w in C if table[u][w]==I):
    symmetries.append([table[table[u][i%256]][v]+256*(i//256) for i in range(512)])
 addresses={}; keys={}
 for j in range(512):
  for i in range(j+1):
   choices=[]
   for perm in symmetries:
    p,q=perm[i],perm[j]
    choices.append((min(p,q),max(p,q),1 if p<=q else -1))
   a,b,sgn=min(choices,key=lambda x:(x[0],x[1]))
   col=keys.setdefault((a,b),len(keys));addresses[i,j]=(col,sgn)
 def row(spec):
  tag,a,h,i,j=spec
  def orbit(k):
   out=[]
   for _ in range(4):out.append(k);k=act(a,h,k)
   return out
  first=orbit(i); out=Counter()
  if tag=='comm':
   for k,l in zip(first,orbit(j)):
    if k!=l:
     col,sgn=addresses[min(k,l),max(k,l)];out[col]+=2*sgn*(1 if k<l else -1)
  elif tag=='shear':
   for k in first:
    if k!=j:
     col,sgn=addresses[min(k,j),max(k,j)];out[col]+=2*sgn
  else:
   second=orbit(j)
   word=(first if tag=='one' else [x for k in first for x in (k,k)] if tag=='two' else [x for pair in zip(first,second) for x in pair])
   for t,k in enumerate(word):
    col,_=addresses[k,k];out[col]+=1
    for l in word[:t]:
     if k!=l:
      col,sgn=addresses[min(k,l),max(k,l)];out[col]+=sgn*(1 if l<k else -1)
  lo=hi=0
  for k,v in out.items():
   lo|=(v&1)<<k;hi|=((v>>1)&1)<<k
  return lo,hi
 bad=[(a,h) for h in H if table[h][h]==I for a in range(256) if h!=I or not rank_two(a)]
 row.symmetries=symmetries;row.addresses=addresses;row.keys=keys;row.act=act;row.C=C;row.H=H
 return row,bad,len(keys),r,tau

def main():
 ap=argparse.ArgumentParser();ap.add_argument('--count',type=int,default=50000);args=ap.parse_args()
 row,bad,n,r,tau=setup();basis=Basis();target=row(('one',I,I,0,0));rng=Random(205125)
 print('points 512 bad',len(bad),'coinvariant coordinates',n,'reflection',r,flush=True)
 for step in range(1,args.count+1):
  a,h=rng.choice(bad);i=rng.randrange(512);j=rng.randrange(512)
  if step%7==0:i=0
  if step%11==0:j=I
  tag=rng.choice(('one','one','pair','pair','shear'))
  spec=(tag,a,h,i,j);basis.insert(row(spec),spec)
  if step%1000==0:
   cert=basis.certificate(target)
   print('rows',step,'ranks',len(basis.units),len(basis.evens),'target',cert is not None,flush=True)
   if cert is not None:
    Path(__file__).with_name('certificate.json').write_text(json.dumps(cert)+'\n');return
 Path(__file__).with_name('result.json').write_text(json.dumps({'rows':args.count,'coordinates':n,'unit_rank':len(basis.units),'even_rank':len(basis.evens),'target_in_sample_span':False})+'\n')
if __name__=='__main__':main()
