"""Replay the small JSON dual against ALL local q, without saved elimination state."""
import json,struct,subprocess,sys,tempfile
from pathlib import Path
from search import setup,I,table,rank_two,MUL
ROOT=Path(__file__).resolve().parent

def main():
 global_mode='--global' in sys.argv
 row,bad,n,_,_=setup(True)
 artifact=ROOT/('global-dual.json' if global_mode else 'averaged-dual.json')
 spec=json.loads(artifact.read_text());beta=int(spec['beta'],16);alpha=int(spec['alpha'],16)
 def chi(r):
  lo,hi=r
  return ((lo&beta).bit_count()+2*((hi&beta).bit_count()+(lo&alpha).bit_count()))%4
 assert chi(row(('one',I,I,0,0)))==2
 coeff=bytearray(512*512)
 for (i,j),(col,sign) in row.addresses.items():
  value=sign*(((beta>>col)&1)+2*((alpha>>col)&1))%4
  coeff[i*512+j]=value
  if i!=j:coeff[j*512+i]=(-value)%4
 queries=list(bad)
 if global_mode:
  canon={MUL[a&3][a>>6]:a for a in (65,130,195)}
  for a in range(256):
   if rank_two(a):
    det=MUL[a&3][a>>6]^MUL[(a>>2)&3][(a>>4)&3]
    queries.append((a,-canon[det]-1))
  assert sum(chi(row(('one',a,I,0,0))) for a in (65,130,195))%4==0
 payload=bytearray(struct.pack('i',len(queries)))+coeff
 for a,h in queries:
  payload+=struct.pack('ii',a,h)
  for i in range(512):
   orbit=[];k=i
   for _ in range(4):orbit.append(k);k=row.act(a,I if h<0 else h,k)
   payload+=struct.pack('4i',*orbit)
 # Working fixtures remain under the project, and are removed after replay.
 fixture=ROOT/'verify-input.bin';fixture.write_bytes(payload)
 try:
  process=subprocess.run([str(ROOT/'check'),str(fixture)],capture_output=True,text=True,check=True,timeout=120)
  assert not process.stdout,process.stdout
  print(process.stderr.strip())
  print('target value 2; full-q replay passes; global extra constraints',global_mode)
 finally:fixture.unlink()
if __name__=='__main__':main()
