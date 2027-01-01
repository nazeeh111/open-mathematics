'use strict'
const el=id=>document.getElementById(id), val=id=>+el(id).value
const set=(id,s)=>{el(id).textContent=s}, on=(id,k,fn)=>el(id).addEventListener(k,fn)
const data=JSON.parse(el('records').textContent)
const names=['Magnet + walk','Walk alone','Magnet alone','Two totals','Power law']
const pct=x=>(100*x).toFixed(5)+'%'
const teal='#00665b',ink='#15343f',muted='#47616a',rust='#a7431d',lineColor='#b3c8c8'
const svg=(w,h,d)=>`<svg xmlns="http://www.w3.org/2000/svg" width="100%" viewBox="0 0 ${w} ${h}" aria-hidden="true">${d}</svg>`
const label=(x,y,text,size=13,color=muted,a='middle',bold=500)=>`<text x="${x}" y="${y}" fill="${color}" text-anchor="${a}" font-weight="${bold}" font-size="${size}">${text}</text>`
const line=(x,y,X,Y,c=lineColor,w=1)=>`<path d="M${x},${y}L${X},${Y}" stroke="${c}" stroke-width="${w}" fill="none"/>`
const dot=(x,y,r,c)=>`<circle cx="${x}" cy="${y}" r="${r}" fill="${c}" stroke="#fff" stroke-width="1.2"/>`
const poly=(p,c,w)=>`<polyline points="${p.map(q=>q.join(',')).join(' ')}" stroke="${c}" fill="none" stroke-width="${w}" stroke-linecap="round" stroke-linejoin="round"/>`
const color=(a,b,t)=>'#'+a.map((v,i)=>Math.round(v+(b[i]-v)*t).toString(16).padStart(2,'0')).join('')
let current=21,shown=false
function table(n){
  const rows=data.trials[n]
  const sums=rows.reduce((s,a)=>s.map((v,i)=>v+a[i]),[0,0,0,0,0,0])
  const pairs=[]
  for(let i=1;i<n-1;i++)for(let j=i+1;j<n;j++){
    pairs.push({i,j,weights:rows[pairs.length].map((q,k)=>q/sums[k])})
  }
  const scores=names.map((_,k)=>pairs.reduce((s,t)=>s+Math.max(0,t.weights[k]-t.weights[5]),0))
  return {pairs,scores}
}
const trials=Object.fromEntries([32,64,128].map(n=>[n,table(n)]))
function event(n,a,b,k){
  let forecast=0,polymer=0,count=0
  for(const p of trials[n].pairs)if(p.i<=a&&p.j>=b){
    count++
    forecast+=p.weights[k];polymer+=p.weights[5]
  }
  return {forecast,polymer,count}
}
function heat(n,a,b,k,shown){
  const pairs=trials[n].pairs,index=shown?5:k
  const values=pairs.map(p=>p.weights[index])
  const lo=Math.log(Math.min(...values)),span=Math.log(Math.max(...values))-lo
  const x=54,y=25,w=363,t=w/(n-1),X=i=>x+(i-1)*t,Y=j=>y+(n-1-j)*t
  let d=label(x,15,'Upper level',13,ink,'start',650)
  const paths=Array.from({length:2},()=>Array(48).fill(''))
  // Same edges for every neighboring pair. Draw batches of equal colors.
  for(const p of pairs){
    const selected=+(p.i<=a&&p.j>=b)
    const m=Math.round(47*Math.max(0,Math.min(1,(Math.log(p.weights[index])-lo)/span)))
    paths[selected][m]+=`M${p.i-1} ${n-1-p.j}h1v1h-1Z`
  }
  d+=`<g transform="translate(${x},${y}) scale(${t})" shape-rendering="crispEdges">`
  for(const layer of [0,1])for(const [j,p] of paths[layer].entries()){
    if(!p)continue
    const col=layer?color([255,232,185],[153,57,16],j/47):color([220,240,234],[0,82,75],j/47)
    d+=`<path d="${p}" fill="${col}"/>`
  }
  d+='</g>'
  // A selection meeting the diagonal is clipped to the triangular support.
  const y0=Y(b)+t,x1=X(a)+t
  let boundary=`M${x} ${y}H${x1}V${Math.min(y0,Y(a+1)+t)}`
  if(a>=b)boundary+=`L${X(b-1)+t} ${y0}`
  boundary+=`H${x}Z`
  d+=`<path d="${boundary}" stroke="#943a13" fill="none" stroke-width="1.7"/>`
  for(const i of [1,n/4,n/2,3*n/4,n-2])d+=label(X(i)+t*.5,y+w+15,i,12)
  for(const j of [2,n/4,n/2,3*n/4,n-1])d+=label(x-9,Y(j)+t*.5+4,j,12,muted,'end')
  d+=label(x+w*.53,y+w+36,'Lower level',13,ink,'middle',650)
  d+=label(342,301,shown?'Polymer':'Forecast',14,muted)
  d+=label(342,328,pct(event(n,a,b,k)[shown?'polymer':'forecast']),21,shown?rust:teal,'middle',700)
  d+=label(342,348,'in selected cells',12,muted)
  return svg(446,430,d)
}
function update(){
  const n=val('size'),a=val('low'),b=val('high'),k=val('rule')
  const v=event(n,a,b,k),T=trials[n]
  set('first',a);set('last',b)
  set('caption',(shown?'Polymer':'Forecast')+' · '+T.pairs.length.toLocaleString('en-US')+' pairs')
  set('selection',v.count.toLocaleString('en-US')+' selected')
  el('plot').innerHTML=heat(n,a,b,k,shown)
  el('plot').setAttribute('aria-label',`${v.count} pairs with lower level at most ${a} and upper level at least ${b}. ${shown?'Polymer':'Forecast'} probability ${pct(shown?v.polymer:v.forecast)}.`)
  set('predicted',pct(v.forecast))
  set('observed',shown?pct(v.polymer):'Hidden')
  set('reveal',shown?'Return to the forecast':'Reveal the polymer count')
  el('reveal').setAttribute('aria-expanded',String(shown));el('chartScores').hidden=!shown
  const error=100*Math.abs(v.forecast-v.polymer)
  set('explanation',shown?`This event differs by ${error.toFixed(5)} percentage points. No set of pairs differs by more than ${(Math.ceil(1e7*T.scores[k])/1e5).toFixed(5)} points.`:'Each forecast was recorded before the large-strip calculation. None uses a fitted polymer value.')
  const target=100*trials[128].scores[0]
  set('scoreNote',shown?`The public target applied to the magnet and walk at 128 rows. Its maximum error was ${target.toFixed(5)} points against a target below 0.5. The walk alone was closer at all three heights.`:'')
  el('rates').innerHTML=shown?T.scores.map((s,j)=>`<div class="bar${k===j?' chosen':''}"><span>${names[j]}</span><i><b style="width:${s*40}%"></b></i><em>${(100*s).toFixed(5)}</em></div>`).join(''):''
}
function change(middle=false){
  const n=val('size')
  el('low').max=n-2;el('high').max=n-1
  el('low').value=String(middle?n/2-1:n/4)
  el('high').value=String(middle?n/2+1:3*n/4)
  update()
}
function cuts(p){
  const count=new Array(33).fill(0)
  for(let i=1;i<p.length;i++)if(Math.abs(p[i]-p[i-1])===31)count[Math.floor(Math.max(p[i],p[i-1])/31)]++
  return count.map((x,j)=>x===1||j===0||j===32?j:-1).filter(x=>x>=0)
}
function gap(levels,t){
  const k=levels.findIndex(x=>x>t)
  return [levels[k-1],levels[k]]
}
function drawPath(){
  const p=data.paths[current],L=cuts(p),a=val('probe1')+.5,b=val('probe2')+.5
  const g=gap(L,a),h=gap(L,b),same=g[0]===h[0]
  const X=i=>20+16*i,at=i=>[X(Math.floor(i/31)+.5+(i%2===0?1:-1)/6),10+9.23*(30-i%31)]
  let d=''
  for(const [u,v] of (same?[g]:[g,h]))d+=`<rect x="${X(u)}" y="7" width="${16*(v-u)}" height="284" fill="${same?'#fae5ce':'#e4f0eb'}"/>`
  let mesh=''
  for(let i=0;i<31*32;i++){
    if(i%31<30)mesh+='M'+at(i)+'L'+at(i+1)
    if(i%2===0&&i<31*31)mesh+='M'+at(i)+'L'+at(i+31)
  }
  d+=`<path fill="none" stroke="#c6d5d7" stroke-width=".9" d="${mesh}"/>`
  for(const j of L)d+=line(X(j),294,X(j),306,teal,2.4)
  for(const j of [0,8,16,24,32])d+=label(X(j),324,j,13)
  for(const j of new Set([...g,...h]))d+=line(X(j),6,X(j),292,teal,1.55)
  const pts=[[20,at(p[0])[1]],...p.map(at),[X(32),at(p[p.length-1])[1]]]
  d+=poly(pts,'#ffffff',7)+poly(pts,ink,4)
  for(const v of [a,b])d+=line(X(v),7,X(v),292,rust,2.1)+dot(X(v),7,4.6,rust)
  el('path').innerHTML=svg(552,330,d)
  set('mark1',a);set('mark2',b);set('verdict',same?'Both in one piece':'Different pieces')
  set('piece',same?`Both heights are between levels ${g[0]} and ${g[1]}. No single crossing separates them.`:`The probes lie between ${g[0]} and ${g[1]}, and between ${h[0]} and ${h[1]}. At least one single crossing separates them.`)
  el('path').setAttribute('aria-label',`Example ${current+1}, ${p.length} sites. ${el('piece').textContent}`)
}
function drawGap(){
  const n=val('depth'),v=data.stats[n][2]
  set('width',n);set('same',(100*v).toFixed(4)+'%')
  const X=j=>55+(j-8)*3.45,Y=v=>160-(v-.13)*1500
  let d=''
  for(const t of [.14,.17,.20,.23])d+=label(45,Y(t)+4,Math.round(100*t)+'%',13,muted,'end')+line(55,Y(t),469,Y(t))
  d+=line(55,Y(1/7),469,Y(1/7),rust,1.7)+label(490,Y(1/7)+4,'1/7',13,rust)
  d+=poly(data.stats.slice(8).map((row,i)=>[X(i+8),Y(row[2])]),teal,2.5)
  for(const j of [8,32,64,96,128])d+=label(X(j),181,j,12)
  d+=dot(X(n),Y(v),5.6,teal)
  el('gapplot').innerHTML=svg(506,190,d)
}
on('size','change',()=>{shown=false;change()})
on('rule','change',update)
for(const id of ['low','high'])on(id,'input',update)
on('quarters','click',()=>change());on('middle','click',()=>change(true))
on('reveal','click',()=>{shown=!shown;update()})
for(const id of ['probe1','probe2'])on(id,'input',drawPath)
on('next','click',()=>{current=(current+1)%data.paths.length;drawPath()})
on('restart','click',()=>{current=21;el('probe1').value='17';el('probe2').value='20';drawPath()})
on('depth','input',drawGap)
change();drawPath();drawGap()

let coinVisible=false
function fair(n,r){
  const u=[1],f=[0]
  let b=1
  for(let i=1;i<=n;i++){
    b*=1-.5/i
    u.push(r===1?Math.sqrt(b):b)
    let z=u[i]
    for(let j=1;j<i;j++)z-=f[j]*u[i-j]
    if(z<=0)throw Error('Nonpositive first return')
    f.push(z)
  }
  const tail=[]
  for(let m=0;m<=n;m++){
    const a=u.slice(0,m+1)
    for(let i=m+1;i<=n;i++){
      let sum=0
      for(let j=1;j<=m;j++)sum+=f[j]*a[i-j]
      a.push(sum)
    }
    tail.push(1-a[n]/u[n])
  }
  return tail
}
const coinLaws=new Map()
function rootChart(){
  const n=val('length'),r=val('copies'),m=val('threshold'),id=n+'-'+r
  if(!coinLaws.has(id))coinLaws.set(id,fair(n,r))
  const f=coinLaws.get(id),p=data.longest[id]
  const X=x=>51+438*x/n,Y=t=>234-t*215
  let d=''
  for(const t of [0,.25,.5,.75,1])d+=label(41,Y(t)+4,Math.round(100*t)+'%',12,muted,'end')+line(51,Y(t),489,Y(t))
  for(const i of [0,n/4,n/2,3*n/4,n])d+=label(X(i),255,i,13)
  d+=label(270,278,'Height cutoff in rows',13,ink,'middle',600)
  d+=line(X(m),12,X(m),235,'#a27738',1.5)
  for(const [v,c] of (coinVisible?[[p,rust],[f,teal]]:[[f,teal]])){
    d+=poly(v.map((u,i)=>[X(i),Y(u)]),c,2.9)
    d+=dot(X(m),Y(v[m]),4.6,c)
  }
  el('rootplot').innerHTML=svg(506,287,d)
  set('over',m+' rows')
  set('coinForecast',pct(f[m]));set('coinMeasure',coinVisible?pct(p[m]):'Hidden')
  set('rootLaw',r===1?'For one polymer the forecast uses square roots of return probabilities. A mark is a level crossed once.':'For two independent polymers, both must cross a marked level exactly once. The forecast uses the unmodified return probabilities.')
  set('unmask',coinVisible?'Hide the polymer data':'Reveal the polymer data')
  el('unmask').setAttribute('aria-expanded',String(coinVisible))
  el('polyKey').hidden=!coinVisible
  const err=100*Math.abs(f[m]-p[m])
  const target=n===128&&m===64?' The 6-point target '+(err<6?'passed.':'was missed.'):''
  set('coinResult',coinVisible?'Absolute error of '+err.toFixed(5)+' percentage points.'+target:'The curve is computed here from the return probabilities of a one-dimensional walk. No polymer measurements enter it.')
  return {f,p}
}
on('length','change',()=>{
  el('threshold').max=String(val('length'));el('threshold').value=String(val('length')/2);coinVisible=false;rootChart()
})
on('copies','change',()=>{coinVisible=false;rootChart()})
on('threshold','input',rootChart)
on('half','click',()=>{el('threshold').value=String(val('length')/2);rootChart()})
on('unmask','click',()=>{coinVisible=!coinVisible;rootChart()})
on('worst','click',()=>{
  const {p,f}=rootChart()
  const e=p.map((v,i)=>Math.abs(v-f[i]))
  el('threshold').value=String(e.indexOf(Math.max(...e)))
  coinVisible=true;rootChart()
})
rootChart()
