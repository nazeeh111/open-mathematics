// Test the offline document, handlers, exact recurrence and all 72 reveal states.
import fs from 'node:fs'
import vm from 'node:vm'
import assert from 'node:assert/strict'
import { createRequire } from 'node:module'
const html=fs.readFileSync('Seams.html','utf8')
const value=html.split('id="records">')[1].split('</script>')[0]
const script=html.split('<script>\n')[1].split('</script>')[0]
assert(!html.includes('fetch(')&&!html.includes('<script src')&&!html.includes('/* DATA */'))
const elements={},handlers={}
for(const m of html.matchAll(/ id="(\w+)"/g)){
 const name=m[1]
 assert(!elements[name])
 elements[name]={clientWidth:530,textContent:'',innerHTML:'',value:'',addEventListener(k,v){handlers[name+':'+k]=v},setAttribute(k,v){this[k]=v}}
}
for(const [k,v] of Object.entries({height:12,block:48,offset:0,magnet:'insert',kind:'spin'}))elements[k].value=String(v)
elements.records.textContent=value
let redraw
const ctx=vm.createContext({window:{addEventListener(k,v){if(k==='resize')redraw=v}},document:{getElementById:id=>elements[id]}})
vm.runInContext(script,ctx)
const call=s=>vm.runInContext(s,ctx)
assert.equal(elements.factor.textContent,'3,344.37×')
assert.equal(elements.var0.textContent,'2199023618359307')
assert.equal(elements.var1.textContent,'3461522525299147851446981638437266821 / 140737488355328')
handlers['none:click']()
assert.equal(elements.var0.textContent,elements.var1.textContent)
handlers['turn:click']()
assert.equal(elements.block.value,'24')
assert.equal(elements.factor.textContent,'1.29×')
handlers['all:click']()
assert.equal(elements.factor.textContent,'3,344.37×')
let tested=0
for(let p=4;p<=20;p++){
  elements.height.value=String(p)
  handlers['height:input']()
  assert.equal(+elements.block.max,p*4)
  for(let m=0;m<=p*4;m+=2){
    elements.block.value=String(m)
    handlers['block:input']()
    const a=call(`word(${p},${m})`)
    assert.equal(a.length,4*p)
    assert.equal(a.filter(Boolean).length,p*2)
    if(p<=7){
      const h=4**p+1,l=(h-1-4*p)/2
      const den=4n**BigInt(2*p+3)
      let q=den,total=den
      for(let j=0;j<h-1;j++){
        const b=j>=l&&j<l+4*p?a[j-l]:j%2===0
        q=den+(b?q*4n:q/4n)
        total+=q
      }
      const [x,y='1']=call('variance('+p+','+m+').fraction').split(' / ')
      assert.equal((BigInt(h)*den+10n*total)*BigInt(y),BigInt(x)*den,'Exact mismatch at '+[p,m])
    }
    assert(!/NaN|Infinity|undefined/.test(elements.curve.innerHTML+elements.seams.innerHTML+elements.newWidth.textContent))
    tested++
  }
}
handlers['reset:click']()
assert.equal(elements.factor.textContent,'3,344.37×')
const records=JSON.parse(value)
assert.equal(records.readings.length,11)
const csv=name=>fs.readFileSync('results/'+name+'.csv','utf8').trim().split('\n').slice(1).map(l=>l.split(','))
const pred=csv('layer_predictions'), interval=csv('layer_bounds')
let reveal=0
for(const name of Object.keys(records.profiles)){
  elements.magnet.value=name
  handlers['magnet:change']()
  for(const [j,row] of records.profiles[name].entries()){
    elements.offset.value=String(j)
    handlers['offset:change']()
    for(const [i,kind] of ['spin','connected'].entries()){
      elements.kind.value=kind
      handlers['kind:change']()
      assert.equal(elements.answer.hidden,true)
      assert.equal(elements.bounds.textContent,'')
      assert.equal(elements.guess.textContent,pred[reveal>>1][3+i])
      handlers['reveal:click']()
      assert.equal(elements.answer.hidden,false)
      assert.equal(elements.bounds.textContent,interval[reveal>>1][3+2*i]+' to '+interval[reveal>>1][4+2*i])
      const desc=elements.difference.textContent
      const err=desc.split(' is ')[1].split('. All')[0]
      const [num,exp]=err.split(' × 10^−')
      assert(+num*10**(-exp)<1e-10)
      assert.equal((elements.diagram.innerHTML.match(/<circle/g)||[]).length,kind==='spin'?2:4)
      assert(!/NaN|Infinity|undefined/.test(elements.profile.innerHTML+elements.diagram.innerHTML))
      reveal++
    }
  }
}
assert.equal(reveal,72)
console.log(tested,'exact variance settings,',reveal,'certified response displays and all presets checked')
if(process.argv.includes('--images')){
 const require=createRequire(import.meta.url)
 const sharp=require('sharp')
 fs.mkdirSync('tmp/lab',{recursive:true})
 for(const [name,width] of [['seams_wide',582],['seams_thin',275]]){
   for(const k of ['curve','seams','diagram','profile'])elements[k].clientWidth=width
   redraw()
   const v=['seams','curve','diagram','profile'].map(k=>elements[k].innerHTML)
   const images=await Promise.all(v.map(t=>sharp(Buffer.from(t)).png().toBuffer()))
   const dims=await Promise.all(images.map(t=>sharp(t).metadata()))
   let y=16
   const tiles=images.map((it,j)=>{let top=y;y+=dims[j].height+24;return {input:it,left:14,top}})
   await sharp({create:{width:width+28,height:y,channels:3,background:'#ffffff'}}).composite(tiles).png().toFile('tmp/lab/'+name+'.png')
 }
}
