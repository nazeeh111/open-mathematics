import fs from 'node:fs'
import vm from 'node:vm'
import assert from 'node:assert/strict'
import { createRequire } from 'node:module'
const html=fs.readFileSync('Levels.html','utf8')
const value=html.split('id="records">')[1].split('</script>')[0]
const script=html.split('<script>\n')[1].split('</script>')[0]
assert(!html.includes('fetch(')&&!html.includes('<script src')&&!html.includes('/* DATA */'))
const elements={},handlers={}
for(const m of html.matchAll(/ id="(\w+)"/g)){
 const name=m[1]
 assert(!elements[name])
 elements[name]={clientWidth:530,textContent:'',innerHTML:'',value:'',addEventListener(k,v){handlers[name+':'+k]=v},setAttribute(k,v){this[k]=v}}
}
for(const [k,v] of Object.entries({size:128,rule:0,probe1:17,probe2:20,depth:128,length:128,copies:1,threshold:64}))elements[k].value=String(v)
elements.records.textContent=value
let redraw
const ctx=vm.createContext({window:{addEventListener(k,v){if(k==='resize')redraw=v}},document:{getElementById:id=>elements[id]}})
vm.runInContext(script,ctx)
const run=expr=>vm.runInContext(expr,ctx)
const read=x=>elements[x].textContent
const input=(i,v,t='input')=>{elements[i].value=String(v);handlers[i+':'+t]()}
const click=i=>handlers[i+':click']()
assert.equal(read('predicted'),'14.50554%')
assert.equal(read('observed'),'Hidden')
assert.equal(read('verdict'),'Both in one piece')
assert.equal(read('same'),'13.9253%')
assert(elements.chartScores.hidden)
const samples=[['forecast',elements.plot.innerHTML],['path',elements.path.innerHTML],['seven',elements.gapplot.innerHTML]]
click('reveal')
assert.equal(read('observed'),'14.47221%')
assert(!elements.chartScores.hidden)
samples.push(['observed',elements.plot.innerHTML])
const scores=fs.readFileSync('results/level_scores.csv','utf8').trim().split('\n').slice(1).map(x=>x.split(','))
for(const n of [32,64,128]){
 input('size',n,'change')
 assert(elements.chartScores.hidden)
 click('reveal')
 const s=scores.filter(r=>+r[0]===n)
 for(let k=0;k<5;k++){
  input('rule',k,'change')
  assert.equal(read('predicted'),(100*Number(s[k][5])).toFixed(5)+'%')
  assert.equal(read('observed'),(100*Number(s[k][7])).toFixed(5)+'%')
  assert(Math.abs(run('trials['+n+'].scores['+k+']')-Number(s[k][3]))<1e-13)
  assert.equal(run('trials['+n+'].pairs.length'),Number(s[k][2]))
 }
 click('middle')
 assert.equal(+read('first'),n/2-1)
 click('quarters')
 assert.equal(+read('last'),3*n/4)
 input('low',n-2);input('high',2)
 assert.equal(read('observed'),'100.00000%')
 assert.equal(read('predicted'),'100.00000%')
 input('low',1);input('high',n-1)
 assert.equal(read('selection'),'1 selected')
 assert(!elements.plot.innerHTML.includes('NaN'))
}
input('probe1',0);input('probe2',31)
assert.equal(read('verdict'),'Different pieces')
const gapAt=run('gap')
for(let k=0;k<24;k++){
 const p=run('data.paths[current]')
 assert.equal(new Set(p).size,p.length)
 for(let j=1;j<p.length;j++){
  const a=Math.min(p[j],p[j-1]),b=Math.max(p[j],p[j-1])
  assert(b-a===1&&Math.floor(a/31)===Math.floor(b/31)||b-a===31&&a%2===0)
 }
 const L=run('cuts(data.paths[current])')
 for(let i=0;i<32;i++)for(let j=i;j<32;j++){
   const same=!L.some(x=>x>i&&x<=j)
   assert.equal(same,gapAt(L,i+.5)[0]===gapAt(L,j+.5)[0])
 }
 click('next')
}
click('restart')
assert(read('piece').includes('16 and 22'))
const gaps=fs.readFileSync('results/level_gaps.csv','utf8').trim().split('\n').map(x=>x.split(','))
for(let j=8;j<=128;j++){
 input('depth',j)
 assert.equal(+read('width'),j)
 assert.equal(read('same'),(100*Number(gaps[j][7])).toFixed(4)+'%')
 assert(!elements.gapplot.innerHTML.includes('NaN'))
}
const root=fs.readFileSync('results/root_forecasts.csv','utf8').trim().split('\n').slice(1).map(r=>r.split(','))
let count=0
for(const n of [16,32,64,128]){
 input('length',n,'change')
 for(const r of [1,2]){
  input('copies',r,'change')
  assert.equal(read('coinMeasure'),'Hidden')
  const {f}=run('rootChart()')
  for(const x of root.filter(x=>+x[0]===n&&+x[1]===r)){
    assert(Math.abs(1-f[+x[2]]-Number(x[3]))<1e-12)
    count++
  }
  click('worst')
  if(n===128)assert.equal(+elements.threshold.value,r===1?19:43)
  click('half')
  if(n===128){
    assert.equal(read('coinMeasure'),r===1?'12.85614%':'35.16921%')
    samples.push(['root'+r,elements.rootplot.innerHTML])
  }
  click('unmask')
 }
}
assert.equal(count,488)
console.log('All 488 binomial predictions recalculated by the page.')
if(process.argv[2]){
 const sharp=createRequire(import.meta.url)('sharp')
 fs.mkdirSync(process.argv[2],{recursive:true})
 for(const [name,s] of samples){
    const v=s.replace('width="100%"','width="780"').replace(' aria-hidden="true"', ' font-family="Helvetica"')
    await sharp(Buffer.from(v)).flatten({background:'#ffffff'}).png().toFile(process.argv[2]+'/levels-'+name+'.png')
 }
}
console.log('Three trials, 15 distances, 24 lattice examples, 12,672 pairs of probes and 121 height probabilities verified.')
