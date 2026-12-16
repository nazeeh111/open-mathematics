"""Independent ideal counts by local elementary divisors in a period basis."""
import json,hashlib
from math import prod,gcd
from itertools import product
from functools import cache
from collections import Counter
from pathlib import Path
from time import monotonic
start=monotonic()
assert __debug__
def read_book():
 b=(Path(__file__).resolve().parents[1]/'evidence/three-partner.json').read_bytes()
 assert hashlib.sha256(b).hexdigest()=='9d4a1ee72fde3fe97dc9aea0e54914f609c0b3373965096a76fee9e4d7341667'
 return json.loads(b)
G=range(1,37)
H=(1,10,26)
K=(1,10,26,36,27,11)
O=[[0]]+[[h*pow(2,i,37)%37 for h in K]for i in range(6)]
P=[[h*pow(2,i,37)%37 for h in H]for i in range(12)]+[[0]]
def expand(u,orbit):
 v=[None]*37
 for x,g in zip(u,orbit):
  for j in g:
   assert v[j] is None
   v[j]=x
 assert None not in v
 return tuple(v)
def shift(t,u):return tuple(t[j*u%37] for j in range(37))
def corr(t):return tuple(sum(a*b for a,b in zip(t,t[j:]+t[:j])) for j in range(37))
def center(t):return sum(i*a for i,a in enumerate(t))%37
def group(t):return tuple(u for u in G if all(t[i]==t[i*u%37]for i in G))
def matrix(t):
 # quotient invariant cyclic module by the all-ones vector, omitting last orbit
 i0=O[-1][0]
 return [[sum(t[(I[0]-j)%37]-t[(i0-j)%37]for j in J)for J in O[:-1]]for I in O[:-1]]
@cache
def terms(mask):
 return [(j,mask^(1<<j),(-1)**(mask>>(j+1)).bit_count())for j in range(6) if mask&(1<<j)]
def det(A):
 # signed expansion by subsets of columns
 d=[1]
 for m in range(1,64):
  row=A[m.bit_count()-1]
  d.append(sum(e*row[j]*d[q]for j,q,e in terms(m)))
 return d[-1]
def profile(A,p,a,f):
 # elementary divisors over Z_p, each unramified residue degree repeated f times
 B=A
 rs=[]
 e=0
 while B:
  unit=next(((i,j) for i,r in enumerate(B)for j,c in enumerate(r) if c%p),None)
  if unit is None:
   e+=1
   assert e<=a
   B=[[v//p for v in r]for r in B]
   continue
  ii,jj=unit
  if e:rs.append(e)
  q=p**(a+1-e)
  r=B[ii]
  inv=pow(r[jj],-1,q)
  B=[[(v-(s[jj]*inv%q)*r[j])%q for j,v in enumerate(s) if j!=jj]for i,s in enumerate(B) if i!=ii]
 assert sum(rs)==a and len(rs)%f==0
 assert all(rs[j]==rs[(j//f)*f]for j in range(len(rs)))
 return tuple(rs[::f])
@cache
def order(p):
 assert 1<p<=167**6 and p!=37
 if p<=37:assert all(p%j for j in range(2,p))
 else:
  assert p%2
  d=p-1
  while d%2==0:d//=2
  for b in (2,3,5,7,11,13,17,19,23,29,31,37):
   if pow(b,d,p)==1:continue
   assert any(pow(b,d<<r,p)==p-1 for r in range(((p-1)//d).bit_length()-1))
 return next(i for i in G if pow(p,i,37)==1)
@cache
def roots(p,a):
 # arbitrary primitive root, beginning from largest base
 q=p**a
 for j in range(p-1,1,-1):
  u=pow(j,(p-1)*p**(a-1)//37,q)
  if u%p!=1:break
 assert pow(u,37,q)==1 and u%p!=1
 return tuple(tuple(pow(u,h*i,q)for i in range(37))for h in (1,2,4,8,16,32))
@cache
def character(p,u):
 # directly obtain kappa for the chosen root u
 x=1
 w=0
 for j in G:
  w=(w*u+1)%p
  x=x*pow(w,j**4%37,p)%p
 y=pow(x,(p-1)//37,p)
 return next(i for i in range(37)if pow(u,i,p)==y)
@cache
def triple(e,c1,c2,c3):
 return Counter((i*c1+j*c2+k*c3)%37 for i,j,k in product(range(e+1),repeat=3))
profiles=Counter()
def bound(t,ps):
 A=matrix(t)
 assert det(A)==prod(ps)>0
 other=fixed=1
 triples=[]
 for p,a in Counter(ps).items():
  d=order(p)
  f=d//gcd(6,d)
  exps=profile(A,p,a,f)
  profiles[d,exps]+=1
  if d%2==0:
   if any(e%2 for e in exps):other=0
  elif d!=1:
   assert d in (3,9)
   other*=prod(e+1 for e in exps)
  else:
   match=[]
   for r in roots(p,a):
    z=sum(x*y for x,y in zip(t,r))
    if z%p:continue
    e=1
    while e<a and z%p**(e+1)==0:e+=1
    match.append(e)
    C=tuple(character(p,r[h]%p)for h in H)
    assert sum(C)%37==0
    fixed*=e+1
    triples.append(triple(e,*C))
   assert tuple(sorted(match))==exps
 hit=sum(prod(m for c,m in terms)for terms in product(*(t.items() for t in triples))
         if sum(c for c,m in terms)%37==0)
 assert hit>fixed and (hit-fixed)%6==0
 return other*((hit-fixed)//6)
def run():
 book=read_book()
 xs_seen=set()
 targets=set()
 stats=Counter()
 exceptions=[]
 energies=Counter()
 for n,(k,ps,xs,ys)in enumerate(book['data']):
  if n%5000==0:print('target',n,'elapsed',round(monotonic()-start,1),flush=True)
  t=expand(k,O)
  assert sum(t)==-342 and t not in targets
  targets.add(t)
  assert group(t)==tuple(sorted(K))
  assert k[1:]==min(k[j:]+k[1:j]for j in range(1,7))
  assert bound(t,ps)==len(ys)
  stats['zero']+=not ys
  assert len(set(map(tuple,ys)))==len(ys)
  good=[]
  for y0 in ys:
   y=tuple(y0)
   assert len(y)==37 and all(type(a)is int and a%2 for a in y) and sum(y)==1 and center(y)==0
   assert corr(y)==tuple(37+4*x for x in t)
   assert group(y)==(1,) and min(shift(y,u)for u in K)==y
   stats['witnesses']+=1
   if max(map(abs,y))<=9:
    stats['bounded']+=1
    # Use the center h, checking order-three orbits about h directly.
    hs=[h for h in range(37) if all((y[(h+j)%37]-y[(h+10*j)%37])%3==0 for j in G)]
    if hs:
     assert len(hs)==1 and hs[0]!=0
     h=hs[0]
     for x in xs:exceptions.append((x,h,(-9*h)%37))
    good.append(y)
  for x in xs:
   assert len(x)==13 and x.isascii() and x.isdigit() and x not in xs_seen
   assert x[:12]==min((x[:12]*2)[i:i+12]for i in range(12))
   xs_seen.add(x)
   u=expand(tuple(int(i)*2-9 for i in x),P)
   assert group(u)==H and sum(u)==1 and center(u)==0
   a=corr(u)
   energies[a[0]]+=1
   v=tuple(668*(j==0)-55-4*t[j] for j in range(37))
   assert sum(shift(a,d)==v for d in (1,2,4,8,16,32))==1
   stats['viable']+=bool(good)
   stats['classes']+=len(good)
 print('targets',len(targets),'inputs',len(xs_seen),'total',stats,flush=True)
 assert len(exceptions)==10 and len({x for x,h,c in exceptions})==5
 assert stats==dict(zero=6859,witnesses=34955,bounded=33892,viable=28202,classes=60439)
 assert len(xs_seen)==40608 and len(targets)==22827
 print('exceptions',sorted(exceptions),'x,h,c')
 print('profiles',profiles)
 print('checks',order.cache_info(),character.cache_info())
 assert all(energies[37+24*j]==v[-1]for j,v in enumerate(book['levels']))
 print('seconds',monotonic()-start)
if __name__=='__main__':run()
