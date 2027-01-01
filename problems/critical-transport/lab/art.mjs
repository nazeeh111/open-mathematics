// Standalone graphics inspection. Rasterize the actual Canvas and SVG commands
// in a local JS runtime without network, browser APIs, or a user profile.
import fs from 'node:fs'
import vm from 'node:vm'
import { createRequire } from 'node:module'
const require=createRequire(import.meta.url)
const sharp=require('sharp')
const {createCanvas}=require('@napi-rs/canvas')
const src=fs.readFileSync('Lab.html','utf-8')
const code=src.split('<script>\n')[1].split('</script>')[0]
const raw=src.split('application/json">')[1].split('</script>')[0]
const out='tmp/lab/'
fs.mkdirSync(out,{recursive:true})
const cases=[
 ['sides',680,386,{page:'sides',show:true}],['sides-phone',284,228,{page:'sides',show:true,pair:'neighbors'}],
 ['sides-edge',512,321,{page:'sides',show:true,pair:'edge'}],
 ['words',690,384,{page:'words',show:true}],['words-phone',276,228,{page:'words',show:true,wk:4,mask:205,shift:-1}],
 ['poly',690,384,{}],['poly-wide',716,400,{show:true,cut:'U',k:8,sample:5}],
 ['crook',580,352,{show:true,cut:'crook',k:8,view:'occ',after:1,log:1}],
 ['rec',692,416,{page:'rec',j:5,q:1,show:true}],['loop',532,328,{page:'loops',stat:'void',show:true}],
 ['magnet',644,386,{page:'sphere',dim:3,control:1,side:128,show:true}],
 ['phone',300,220,{cut:'B',k:8,show:true}],['narrow',272,268,{page:'rec',j:5,q:0,show:true}],
 ['narrow-sphere',284,268,{page:'sphere',dim:5,side:24,rule:'B',show:true}]]
for(let [name,w,h,values] of cases){
 const can=createCanvas(w,h),nodes={}
 for(const x of [...src.matchAll(/\bid="(\w+)"/g)].map(m=>m[1]).concat(['sphereChart'])){
   nodes[x]={clientWidth:w,clientHeight:h,hidden:false,innerHTML:'',style:{},setAttribute(){},addEventListener(){},getContext(){return can.getContext('2d')}}
 }
 nodes.values.textContent=raw
 const document={getElementById:id=>nodes[id],querySelectorAll:()=>[],addEventListener(){}}
 const window={devicePixelRatio:1,addEventListener(){}}
 const context=vm.createContext({document,window})
 vm.runInContext(code+'\nObject.assign(state,'+JSON.stringify(values)+');render()',context)
 async function svg(v){
   let u=v.replace('<svg ','<svg xmlns="http://www.w3.org/2000/svg" font-family="Helvetica" ')
   return sharp(Buffer.from(u)).resize(w).png().toBuffer()
 }
 let rawTop=values.page==='sphere'?await svg(nodes.sphereChart.innerHTML):can.toBuffer('image/png')
 const top=await sharp(rawTop).flatten({background:'#fff'}).png().toBuffer()
 const bot=await svg(nodes.plot.innerHTML)
 const y=(await sharp(top).metadata()).height
 await sharp({create:{width:w+16,height:y+(await sharp(bot).metadata()).height+32,channels:3,background:'#fff'}})
    .composite([{input:top,top:4,left:8},{input:bot,top:y+20,left:8}]).png().toFile(out+name+'.png')
 console.log(name,nodes.forecast.innerHTML.replace(/<[^>]+>/g,' ').trim().slice(-55))
}
