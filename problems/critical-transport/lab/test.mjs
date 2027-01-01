// Exercise the packaged code, actual data and DOM event handlers without a browser or downloads.
import fs from 'node:fs'
import vm from 'node:vm'
import assert from 'node:assert/strict'
const text=fs.readFileSync('Lab.html','utf-8')
const code=text.split('<script>\n')[1].split('</script>')[0]
const values=text.split('application/json">')[1].split('</script>')[0]
assert(!text.includes('fetch(')&&!text.includes('src="http'))
const D=JSON.parse(values),listeners={},nodes={},canvasOps=[]
const inert=()=>{}
const canvas={setTransform:inert,clearRect:inert,scale:inert,moveTo:inert,lineTo:inert,fillText:inert,beginPath:inert,fill:inert,stroke:inert,
   setLineDash:inert,closePath:inert,arc(x,y,r){assert(Number.isFinite(x+y+r));canvasOps.push(1)}}
for(let id of [...text.matchAll(/\bid="(\w+)"/g)].map(m=>m[1]).concat(['sphereChart'])){
 nodes[id]={clientWidth:620,clientHeight:380,textContent:'',innerHTML:'',hidden:false,style:{},offsetWidth:165,offsetHeight:98,
     addEventListener:(e,f)=>{listeners['canvas:'+e]=f},setAttribute(k,v){this[k]=v},
     getBoundingClientRect:()=>({left:0,top:0,width:620,height:380}),getContext:()=>canvas}
}
nodes.values.textContent=values
const document={getElementById(id){assert(id in nodes,id);return nodes[id]},querySelectorAll:()=>[],
  querySelector:()=>null,addEventListener(e,f){listeners[e]=f}}
const window={addEventListener:inert,devicePixelRatio:1}
const ctx=vm.createContext({document,window,console,clearTimeout,setTimeout})
vm.runInContext(code,ctx)
function button(e){listeners.click({target:{closest:()=>e}})}
function page(v){button({dataset:{page:v}})}
function act(k,v=0){button({dataset:{action:k,value:String(v)}})}
function select(k,v){listeners.change({target:{dataset:{select:k},value:String(v)}})}
function reveal(){button({id:'reveal',dataset:{}})}
function valid(){
 assert(nodes.title.textContent.length>5)
 assert(nodes.plot.innerHTML.includes('polyline'))
 for(const n of Object.values(nodes))assert(!/undefined|NaN|Infinity/.test(n.innerHTML))
 canvasOps.length=0
}
assert(nodes.forecast.innerHTML.includes('45.435%'))
assert.equal(nodes.answer.hidden,true)
reveal()
assert(nodes.answer.innerHTML.includes('45.679%'))
let honey=0,rec=0,loop=0,mag=0
for(const [k,cases] of Object.entries(D.grid)){
 act('k',k)
 for(const [c,r] of Object.entries(cases)){
   if(!r.R0)continue
   select('cut',c)
   assert(nodes.answer.innerHTML.includes((100*r.R0).toFixed(3)+'%'))
   select('view','path')
   const active=nodes.caption.innerHTML
   act('next')
   act('after',1)
   assert(nodes.caption.innerHTML.includes('conditional'))
   for(const field of ['occ','walk','magnet']){select('view',field);valid()}
   act('log',1);valid();act('log',0)
   honey++
 }
}
page('rec');reveal()
for(let j=1;j<=5;j++)for(let q=0;q<3;q++){
  act('j',j);act('q',q);act('next');valid()
  const answer=(100*D.rec[j].cases[q].prob).toFixed(3)+'%'
  assert(nodes.forecast.innerHTML.includes(answer))
  assert(nodes.answer.innerHTML.includes(answer))
  rec++
}
page('loops');reveal()
for(const mode of ['mean','void','half'])for(const r of D.nest){
  if(r.case==='full')continue
  select('stat',mode);select('loop',r.case);act('k',r.k);act('fug',r.n)
  assert(nodes.answer.innerHTML.includes(r[{mean:'mean_drop',void:'void_ratio',half:'half_ratio'}[mode]].toFixed(6)))
  valid();loop++
}
page('sphere');reveal()
for(const [d,L,r,a,b,W,H,z0,z,m] of D.sphere){
  act('dim',d);act('rule',r);select('side',L);select('control',a<0?2:a>0?3:b)
  valid();assert(nodes.answer.innerHTML.includes(m.toFixed(6)))
  assert(nodes.forecast.innerHTML.includes(z.toFixed(6)));mag++
}
page('poly');act('k',2);page('loops');valid()
assert.equal(nodes.answer.hidden,true)
assert.deepEqual([honey,rec,loop,mag],[77,15,288,276])
console.log({honey,rec,loop,mag})
page('words')
assert.equal(nodes.answer.hidden,true)
assert(nodes.forecast.innerHTML.includes("4.572%"))
reveal()
assert(nodes.answer.innerHTML.includes("0.004798"))
let total=0
for(const k of [2,4,6,8])for(const j of [-1,0,1]){
 act('wk',k);act('shift',j)
 for(const rule of ['all','avoid','exact']){
   select('condition',rule)
   for(const m of [0,1,22,42,84,127,170,254,255]){
     act('mask',m);valid()
     const z=D.words[k][j].probability.reduce((v,q,i)=>v+((rule==='all'?(i&m)===m:rule==='avoid'?(i&m)===0:i===m)?q:0),0)
     assert(nodes.answer.innerHTML.includes((100*z).toFixed(z<.001?5:3)+'%'))
     total++
   }
 }
 act('mask',0)
 for(let t=0;t<8;t++){act('bit',t);assert(nodes.actions.innerHTML.includes('aria-pressed="true"'))}
 let coords=vm.runInContext("drawing.regions.at(-1)",ctx)
 listeners['canvas:click']({clientX:coords[0],clientY:coords[1]})
 assert.equal(vm.runInContext("state.mask",ctx),127)
}
assert.equal(total,324)
const r=vm.runInContext('Object.values(data.words).flatMap(ks=>Object.values(ks).flatMap(q=>q.probability.map((p,i)=>wordTotal(q.probability,i,"exact")===p)))',ctx)
assert.equal(r.length,3072);assert(r.every(Boolean))
console.log({patternEvents:total,atoms:r.length})
page('sides')
assert.equal(nodes.answer.hidden,true)
assert(nodes.forecast.innerHTML.includes('1.2024%'))
reveal()
assert(nodes.answer.innerHTML.includes('1.2922%'))
let sideEvents=0
for(const [k,ks] of Object.entries(D.sides))for(const [j,rows] of Object.entries(ks))for(const [s,record] of Object.entries(rows)){
 act('sk',k);act('sj',j);select('pair',s)
 for(let i=0;i<4;i++){
    select('which',i);valid()
    const small=p=>(p*100).toFixed(p<.001?5:4)+'%'
    assert(nodes.answer.innerHTML.includes(small(record.truth[i])))
    assert(nodes.forecast.innerHTML.includes(small(record.guess[i])))
    assert(nodes.actions.innerHTML.includes((record.paths[i].length-1)+' steps'))
    assert(nodes.plot.innerHTML.includes('Two-point forecast')||nodes.legend.innerHTML.includes('Two-point forecast'))
    sideEvents++
 }
}
assert.equal(sideEvents,108)
console.log({sideEvents})
