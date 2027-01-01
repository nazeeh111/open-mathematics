'use strict'
const el=id=>document.getElementById(id)
const data=JSON.parse(el('records').textContent)
const ink='#162e37',sea='#006357',gold='#ae731b',rust='#ab432a',grid='#dae4df',muted='#526769'
function gcd(a,b){while(b){const c=a%b;a=b;b=c}return a}
function variance(power,sorted){
  const h=4n**BigInt(power)+1n, n=BigInt(sorted/2), den=4n**(n+3n)
  const left=(h-1n-2n*n)/4n, right=(h-1n)/2n-left-n
  let q=den,sum=den
  function pairs(k){
    sum+=(den*9n/4n+5n*q)*k+den*25n*k*(k-1n)/8n
    q+=5n*k*den/4n
  }
  pairs(left)
  for(let j=0n;j<n;j++){q=den+4n*q;sum+=q}
  for(let j=0n;j<n;j++){
    if(q%4n)throw Error('Unexpected denominator')
    q=den+q/4n;sum+=q
  }
  pairs(right)
  const numerator=h*den+10n*sum, g=gcd(numerator,den)
  const fraction=String(numerator/g)+(den===g?'':' / '+String(den/g))
  return {fraction,sd:Math.sqrt(Number(numerator)/Number(den)),h}
}
function word(power,sorted){
  const n=sorted/2, start=2*power-2*Math.ceil(n/2)
  return Array.from({length:4*power},(_,i)=>
    i<start||i>=start+sorted?i%2===0:i<start+n)
}
const pretty=(x,d)=>x.toLocaleString('en-US',{maximumFractionDigits:d,minimumFractionDigits:d})
const widthFmt=x=>x>=1e13?x.toExponential(6).replace('e+',' × 10^'):pretty(x,x<1e5?2:0)
const attrs=(s,y,c,size=12,anchor='start',bold=0)=>
    `y="${y}" fill="${c}" font-size="${size}" text-anchor="${anchor}" font-weight="${bold?700:400}"${s}`
const label=(x,y,t,c=muted,z=12,a='start',b=false)=>`<text x="${x}" ${attrs('',y,c,z,a,b)}>${t}</text>`
const line=(x,y,w,h,c=grid,z=1,d='')=>`<line x1="${x}" y1="${y}" x2="${w}" y2="${h}" stroke="${c}" stroke-width="${z}" ${d}/>`
const dot=(x,y,r,c)=>`<circle cx="${x}" cy="${y}" r="${r}" fill="${c}" stroke="white" stroke-width="1.6"/>`
const poly=(pts,c,z=2.5)=>`<polyline points="${pts.map(p=>p.join(',')).join(' ')}" fill="none" stroke="${c}" stroke-width="${z}" stroke-linejoin="round" stroke-linecap="round"/>`
const plot=(w,h,title,content)=>`<svg xmlns="http://www.w3.org/2000/svg" width="${w}" height="${h}" viewBox="0 0 ${w} ${h}" font-family="Helvetica,Arial,sans-serif" role="img" aria-label="${title}">${content}</svg>`
const boxWidth=(id,cap=620)=>Math.max(244,Math.min(cap,Math.floor(el(id).clientWidth||500)))
function strip(p,m){
  const w=boxWidth('seams',520),a=word(p,m),d=w/a.length
  const s=a.map((v,i)=>line(d*(i+.5),v?4:18,d*(i+.5),36,v?sea:gold,Math.max(1.2,d*.64),'stroke-linecap="round"')).join('')
  return plot(w,40,'Central block with '+a.filter(Boolean).length+' strong and '+a.filter(v=>!v).length+' weak seams',s)
}
function chart(p,m){
  const w=boxWidth('curve'),h=w<390?193:237,x0=w<360?42:58,x1=w-17,b=h-45,t=18
  const y0=variance(p,0).sd
  const v=Array.from({length:2*p+1},(_,i)=>variance(p,2*i).sd/y0)
  const L=Math.max(1,Math.ceil(Math.log10(v.at(-1))))
  const X=i=>x0+(x1-x0)*i/(4*p)
  const Y=v=>b-(b-t)*Math.log10(v)/L
  let s=''
  for(let i=0;i<=L;i++){
    const y=Y(10**i),tick=i>2?i===6?'1M':10**(i-3)+'k':String(10**i)
    s+=line(x0,y,x1,y)+label(x0-7,y+4,tick+'×',muted,11.5,'end')
  }
  for(let i=0;i<=4*p;i+=p)s+=label(X(i),b+18,i,ink,12,'middle')
  s+=line(X(2*p),t,X(2*p),b,muted,1,'stroke-dasharray="3 4"')
  s+=label(X(2*p)-6,t+12,'Threshold',muted,11,'end')
  s+=poly(v.map((a,i)=>[X(2*i),Y(a)]),rust,2.75)
  const x=X(m),y=Y(v[m/2])
  s+=line(x,b,x,y,sea,1.1,'stroke-dasharray="3 3"')+dot(x,y,5.4,sea)
  s+=label((x0+x1)/2,h-4,'Number of seams sorted',ink,12,'middle')
  return plot(w,h,'Width multiplier as more seams are sorted. Current multiplier '+pretty(v[m/2],4),s)
}
function update(){
  const p=Number(el('height').value)
  el('block').max=String(p*4)
  const m=2*Math.min(2*p,Math.round(Number(el('block').value)/2))
  el('block').value=String(m)
  const a=variance(p,0),b=variance(p,m)
  el('total').textContent=a.h.toLocaleString('en-US')
  el('height').setAttribute('aria-valuetext',el('total').textContent+' rows')
  el('length').textContent=String(m)
  el('max').textContent=String(4*p)
  el('factor').textContent=pretty(b.sd/a.sd,b.sd/a.sd<1.05?5:2)+'×'
  el('seams').innerHTML=strip(p,m)
  el('curve').innerHTML=chart(p,m)
  el('sequence').textContent=`The central ${p*4} seams contain ${2*p} of each kind. ${m<3?'They alternate.':'The sorted interval contains '+m/2+' strong, then '+m/2+' weak.'}`
  el('initial').textContent=widthFmt(a.sd)
  el('newWidth').textContent=widthFmt(b.sd)
  el('var0').textContent=a.fraction
  el('var1').textContent=b.fraction
  for(const [id,k] of [['none',0],['turn',2*p],['all',4*p]])el(id).setAttribute('aria-pressed',String(m===k))
}
function scale(power,m){
  el('height').value=String(power);el('block').max=String(4*power);el('block').value=String(m);update()
}
const setBlock=j=>()=>scale(+el('height').value,j*(+el('height').value))
el('none').addEventListener('click',setBlock(0))
el('turn').addEventListener('click',setBlock(2))
el('all').addEventListener('click',setBlock(4))
el('reset').addEventListener('click',()=>scale(12,48))
el('height').addEventListener('input',update)
el('block').addEventListener('input',update)

let revealed=false
const points=()=>data.profiles[el('magnet').value]
function offsetSelected(){
  const index=+el('offset').value
  const rows=points()
  return {index,rows,r:rows[index],kind:el('kind').value}
}
function diagram(r,four){
  const w=boxWidth('diagram',480),dx=(w-28)/19,h=+r.rows,height=dx*(.86*h+.7)+18
  const A=(t,j)=>14+t*dx, B=(t,j)=>10+dx*.86*(h-j)+(((t+j)%2)?dx*.21:0)
  let s=''
  for(let j=1;j<=h;j++)for(let t=0;t<=19;t++){
    if(t<19)s+=line(A(t),B(t,j),A(t+1),B(t+1,j),'#9bb3ae',1)
    if(j<h&&(t+j)%2===0)s+=line(A(t),B(t,j),A(t),B(t,j+1),'#9bb3ae',1)
  }
  for(const c of four?[0,2]:[0])s+=dot(A(c),B(c,1),4.7,sea)+dot(A(+r.offset+c),B(+r.offset+c,h),4.7,rust)
  return plot(w,height,`${h} honeycomb rows. Marked spins on the lower and upper boundaries, offset ${r.offset}`,s)
}
function profile(rows,kind,index){
  const w=boxWidth('profile'),h=177,x0=62,x1=w-17,t=12,b=143
  const values=rows.map(r=>+r[kind]),max=Math.max(...values)
  const X=i=>x0+(x1-x0)*i/8,Y=v=>b-(b-t)*v/max
  let s=''
  for(const f of [0,.5,1]){
    let val=max*f
    s+=line(x0,Y(val),x1,Y(val))+label(x0-7,Y(val)+4,val===0?'0':val.toPrecision(3),muted,11,'end')
  }
  s+=poly(values.map((v,i)=>[X(i),Y(v)]),sea)
  values.forEach((v,i)=>{
    s+=dot(X(i),Y(v),i===index?5.5:3.4,i===index?rust:sea)
    if(!(i%2)||w>350)s+=label(X(i),b+19,rows[i].offset,muted,12,'middle')
  })
  return plot(w,h,'Nine predicted values by horizontal offset',s)
}
function display(){
  const {r,index,rows,kind}=offsetSelected()
  el('guess').textContent=r[kind]
  el('diagram').innerHTML=diagram(r,kind==='connected')
  el('profile').innerHTML=profile(rows,kind,index)
  el('pairInfo').textContent=kind==='spin'?'The green and red circles mark one spin on each edge.':'Each color marks two neighboring boundary spins. Compare the products on the two edges.'
  el('answer').hidden=!revealed
  el('reveal').textContent=revealed?'Hide the spin result':'Reveal the spin result'
  el('reveal').setAttribute('aria-expanded',String(revealed))
  el('bounds').textContent=revealed?r[kind+'_lo']+' to '+r[kind+'_hi']:''
  el('difference').textContent=revealed?'Maximum absolute error for this prediction is '+r[kind+'_bound']+'. All 72 targets passed.':''
}
function resetOffsets(){
  let i=+el('offset').value||0
  el('offset').innerHTML=points().map((r,j)=>`<option value="${j}">${r.offset} half-pitches</option>`).join('')
  el('offset').value=String(i)
  revealed=false;display()
}
el('magnet').addEventListener('change',resetOffsets)
for(const id of ['kind','offset'])el(id).addEventListener('change',()=>{revealed=false;display()})
el('reveal').addEventListener('click',()=>{revealed=!revealed;display()})
el('inputs').innerHTML=data.readings.map(a=>`<tr>${a.map(t=>'<td>'+t+'</td>').join('')}</tr>`).join('')
window.addEventListener('resize',()=>{update();display()})
update();resetOffsets()
