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

// Exercise the actual event handlers as well as the mathematical core.
// This small DOM fixture checks state and SVG, not a browser's page layout.
const els = new Map()
for(const [,id] of doc.matchAll(/ id="([^"]+)"/g)){
  assert(!els.has(id))
  els.set(id,{id, value:'', hidden:id==='switches', setAttribute(k,v){this[k]=String(v)}})
}
const elem = id=>{assert(els.has(id),id);return els.get(id)}
elem('height').value='.42'
const presets=Array.from(doc.matchAll(/data-d="([^"]+)"/g),([,d])=>({
  dataset:{d},setAttribute(k,v){this[k]=String(v)}
}))
assert.equal(presets.length,6)
const dom={
  document:{getElementById:elem,querySelectorAll(selector){assert.equal(selector,'[data-d]');return presets}},
  window:{addEventListener(type,cb){assert.equal(type,'resize');this.resize=cb}},
  innerWidth:980
}
const callbacks=doc.split('<script>')[1].split('</script>')[0]
runInNewContext(source+'\n'+callbacks,dom)
const click=id=>elem(id).onclick()
function slider(id,value){
  const target=elem(id)
  target.value=String(value)
  target.oninput({target})
}
function svg(id){
  const result=elem(id).innerHTML
  assert.match(result,/<circle /)
  assert.doesNotMatch(result,/undefined|NaN|Infinity/)
  for(const [,key] of result.matchAll(/var\((--[\w-]+)\)/g))assert(doc.includes(key+':'),key)
  return result
}
assert.match(elem('verdict').textContent,/four/)
for(const width of [320,640,1080]){
  dom.innerWidth=width
  dom.window.resize()
  for(const btn of presets){
    btn.onclick()
    assert.equal(btn['aria-pressed'],'true')
    assert.equal(presets.filter(b=>b['aria-pressed']==='true').length,1)
    const hasArcs=btn.dataset.d==='.5'||btn.dataset.d==='2.8'
    assert.equal(elem('phase').innerHTML.includes('Colour 3'),hasArcs)
    if(hasArcs)assert.match(svg('ringDrawing'),/stroke-dasharray="1 7"/)
    if(!elem('swap').disabled)click('swap')
    if(!elem('pole').disabled)click('pole')
    svg('ringDrawing')
  }
  for(const dist of [0,.001,.4,.401,.63,.631,.999,1,1.001,1.95,2,2.23,2.645,2.646,3,3.2]){
    slider('dist',dist)
    if(dist>3)assert.match(elem('contactText').textContent,/No unit contact/)
    if(!elem('angle').disabled)slider('angle',-limit(dist))
    svg('ringDrawing')
  }
  click('tabS')
  assert(elem('rings').hidden&&!elem('switches').hidden)
  for(const h of [0,.001,.42,.6]){
    slider('height',h)
    click('flat')
    assert.equal(elem('flat')['aria-pressed'],'true')
    assert.equal(elem('gapResult').textContent,h?'Two choices remain':'At the centre')
    click('curve')
    assert.equal(elem('gapResult').textContent,h?'Neither disk reaches P':'At the centre')
    assert(elem('gapRead').textContent.includes((h*h).toFixed(6)))
    svg('gapDrawing')
  }
  click('tabR')
  assert(elem('switches').hidden&&!elem('rings').hidden)
}
console.log('OK control events, state changes and SVG output')
