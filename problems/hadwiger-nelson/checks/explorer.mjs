// Numerical regression of the diagrams against the distance and endpoint formulae.
// For the proofs use the rational checkers and the accompanying text.
import {readFileSync} from 'node:fs'
import {runInNewContext} from 'node:vm'
import assert from 'node:assert/strict'
const doc=readFileSync(new URL('../circles.html',import.meta.url),'utf8')
const source=doc.split('<script id="geometry">')[1].split('</script>')[0]
const {d0,root,point,contact,arcs,limit}=runInNewContext(source+';Geometry')
const close=(x,y)=>assert(Math.abs(x-y)<1e-8,[x,y].join(' != '))
const mod=t=>(t%360+360)%360
const contains=([a,b],x)=>mod(x-a+1e-9)<=b-a+2e-9
const check=(K,x)=>{let w=K.filter(r=>contains(r,x)).map(r=>r[2]);assert(w.length>0);return w}
const disjoint=(A,B)=>assert(A.every(a=>!B.includes(a)))
let tests=0
for(const d of [d0,root,...Array.from({length:3201},(_,i)=>i/1000)]){
  const sectors=[arcs(d,0),arcs(d,1)]
  const covered=d<d0||d>root
  assert.equal(covered,!!sectors[0].length)
  for(const block of sectors)if(covered){
    close(block.reduce((t,[a,b])=>t+b-a,0),360)
    for(const [a,b] of block)for(const x of [a,b,(a+b)/2]){
      for(const offset of [-60,60])disjoint(check(block,x),check(block,x+offset))
    }
  }
  if(d>3){assert(!contact(d,0).length);continue}
  const angles=Array.from({length:31},(_,j)=>limit(d)*(2*j/30-1))
  if(covered)angles.push(...sectors[0].flatMap(([a,b])=>[a,b]))
  for(const side of [0,1])for(const a of angles){
    const v=point(d,side,a),ts=contact(d,a)
    if(ts===null){assert(d===1);close(a,0);continue}
    if(Math.abs(a)<=limit(d))assert(ts.length>0)
    for(const b of ts){
      const u=point(d,1-side,b)
      close(Math.hypot(v[0]-u[0],v[1]-u[1]),1)
      if(covered)assert(check(sectors[side],a).every(c=>!check(sectors[1-side],b).includes(c)), JSON.stringify({d,side,a,b}))
      tests++
    }
  }
}
console.log('OK', tests,'unit contacts, geometric regression only')
