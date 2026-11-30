"""Cutting-plane search with exhaustive compiled checking of each proposed dual."""
import json,pickle,struct,subprocess,time,sys
from pathlib import Path
from random import Random
from search import setup,Basis,I,table,add,MUL,rank_two
ROOT=Path(__file__).resolve().parent

def main():
 global_mode='--global' in sys.argv
 averaged=global_mode or '--averaged' in sys.argv
 start=time.monotonic();row,bad,n,r,tau=setup(averaged);target=row(('one',I,I,0,0))
 prefix='global-' if global_mode else 'averaged-' if averaged else ''
 checkpoint=ROOT/(prefix+'basis.pickle')
 source=checkpoint if checkpoint.exists() else ROOT/'averaged-basis.pickle' if global_mode else checkpoint
 if source.exists():basis=pickle.loads(source.read_bytes());print('loaded basis',len(basis.units),len(basis.evens),flush=True)
 else:
  basis=Basis();rng=Random(205125)
  for step in range(1,12001) if averaged else range(1,30001):
   a,h=rng.choice(bad);i=rng.randrange(512);j=rng.randrange(512)
   if step%7==0:i=0
   if step%11==0:j=I
   tag=rng.choice(('one','one','pair','pair','shear'))
   spec=(tag,a,h,i,j);basis.insert(row(spec),spec)
   if step%5000==0:print('warmup',step,len(basis.units),len(basis.evens),round(time.monotonic()-start,1),flush=True)
  checkpoint.write_bytes(pickle.dumps(basis,pickle.HIGHEST_PROTOCOL))
 def evalspec(spec):
  tag,a,h,i,j=spec
  if tag=='detadd':return add(add(row(('one',65,I,0,0)),row(('one',130,I,0,0))),row(('one',195,I,0,0)))
  if tag=='goodone':return add(row(('one',a,I,i,0)),row(('one',-h-1,I,0,0)))
  if tag=='goodpair':return row(('pair',a,I,i,j))
  return row(spec)
 if global_mode:basis.insert(evalspec(('detadd',0,0,0,0)),('detadd',0,0,0,0))
 # Since the dual is invariant under tau, one representative of each q orbit suffices.
 u=22;inv=next(v for v in row.C if table[u][v]==I)
 def conjugate(x):return table[table[u][x]][inv]
 remaining=set(bad);reps=[]
 while remaining:
  q=min(remaining);reps.append(q);a,h=q
  for u0 in row.C:
   v0=next(v for v in row.C if table[u0][v]==I)
   for w0 in (row.C if averaged else [v0]):remaining.discard((table[table[u0][a]][w0],table[table[u0][h]][v0]))
 if global_mode:
  good_remaining={a for a in range(256) if rank_two(a)}
  canon={MUL[(a&3)][a>>6]:a for a in (65,130,195)}
  while good_remaining:
   a=min(good_remaining);det=MUL[a&3][a>>6]^MUL[(a>>2)&3][(a>>4)&3];reps.append((a,-canon[det]-1))
   for u0 in row.C:
    for v0 in row.C:good_remaining.discard(table[table[u0][a]][v0])
 suffix=bytearray()
 for a,h in reps:
  suffix+=struct.pack('ii',a,h)
  for i in range(512):
   orbit=[];k=i
   for _ in range(4):orbit.append(k);k=row.act(a,I if h<0 else h,k)
   suffix+=struct.pack('4i',*orbit)
 print('exhaustive q representatives',len(reps),flush=True)
 for iteration in range(1,501):
  cert=basis.certificate(target)
  if cert is not None:
   (ROOT/(prefix+'certificate.json')).write_text(json.dumps(cert)+'\n')
   print('MEMBERSHIP',len(cert),'terms',iteration,round(time.monotonic()-start,1),flush=True)
   return
  # A binary functional on the even-coordinate quotient separating target.
  residual,_=basis.reduce(target);free=residual[1].bit_length()-1;beta=1<<free
  for k,(v,_) in sorted(basis.evens.items()):
   if (v&beta).bit_count()&1:beta|=1<<(k-1)
  assert (target[1]&beta).bit_count()&1
  alpha=0
  for k,((lo,hi),_) in sorted(basis.units.items()):
   value=((lo&beta).bit_count()+2*(hi&beta).bit_count())%4
   assert value%2==0
   if ((value//2)^((lo&alpha).bit_count()&1)):alpha|=1<<(k-1)
  def chi(lo,hi):return ((lo&beta).bit_count()+2*((hi&beta).bit_count()+(lo&alpha).bit_count()))%4
  assert chi(*target)==2
  assert all(chi(*v)==0 for v,_ in basis.units.values())
  assert all(chi(0,v)==0 for v,_ in basis.evens.values())
  coeff=bytearray(512*512)
  for (i,j),(col,sign) in row.addresses.items():
   value=sign*(((beta>>col)&1)+2*((alpha>>col)&1))%4
   coeff[i*512+j]=value
   if i!=j:coeff[j*512+i]=(-value)%4
  candidate=ROOT/(prefix+'candidate.bin');candidate.write_bytes(struct.pack('i',len(reps))+coeff+suffix)
  proc=subprocess.run([str(ROOT/'check'),str(candidate)],capture_output=True,text=True,check=True,timeout=60)
  lines=proc.stdout.splitlines();old=(len(basis.units),len(basis.evens))
  if not lines:
   (ROOT/(prefix+'dual.json')).write_text(json.dumps({'beta':hex(beta),'alpha':hex(alpha),'target_value':2,'q_representatives':len(reps),'checker':proc.stderr.strip()})+'\n')
   print('NONMEMBERSHIP',proc.stderr.strip(),round(time.monotonic()-start,1),flush=True)
   return
  for line in lines:
   tag,a,h,i,j=line.split();spec=(tag,int(a),int(h),int(i),int(j));basis.insert(evalspec(spec),spec)
  new=(len(basis.units),len(basis.evens))
  print('iteration',iteration,'violations',len(lines),'ranks',new,'seconds',round(time.monotonic()-start,1),flush=True)
  assert new!=old,'violations must increase rank'
  if iteration%10==0:checkpoint.write_bytes(pickle.dumps(basis,pickle.HIGHEST_PROTOCOL))
 checkpoint.write_bytes(pickle.dumps(basis,pickle.HIGHEST_PROTOCOL))
if __name__=='__main__':main()
