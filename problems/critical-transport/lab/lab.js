'use strict'
const $=id=>document.getElementById(id),data=JSON.parse($('values').textContent)
const state={page:'poly',sk:8,sj:0,pair:'primary',which:1,wk:8,mask:42,shift:0,condition:'exact',k:8,cut:'L',show:false,view:'path',after:0,sample:0,log:0,j:5,q:1,
             loop:'U',fug:2,stat:'mean',dim:3,rule:'A',side:128,control:1}
const cuts={L:'Left notch',B:'Deep notch',P:'One corner',S:'Staggered corners',U:'Narrow passage',wall:'One wall',
            twowalls:'Two walls',slit:'Thin slit',taper:'Taper',steps:'Steps',crook:'Offset corners'}
const setText=(id,text)=>{$(id).textContent=text}
const html=(id,text)=>{$(id).innerHTML=text}
const fmt=(v,d=3)=>Number(v).toFixed(d).replace(/^-0\.000$/,'0.000')
const perc=(v,d=3)=>fmt(v*100,d)+'%'
const sep=x=>x.toLocaleString('en-US')
const sea='#00685d',rust='#ad4a25',ink='#192e35',blue='#446697',grid='#dde5e3',muted='#53686c'
const cases=[[0,0],[0,1],[-.03,1],[.03,1]]
const metric=(label,val,hint='')=>`<div class="metric"><span>${label}</span><strong>${val}</strong></div>${hint?'<div class="hint">'+hint+'</div>':''}`
const large=(val,label)=>`<div class="big">${val}</div><div class="biglabel">${label}</div>`
const eq=text=>`<div class="equation">${text}</div>`
const key=(col,name)=>`<span class="key"><i style="background:${col}"></i>${name}</span>`
const opt=(id,label,items,compact=false)=>`<label>${compact?'':label}<select data-select="${id}" aria-label="${label}">${items.map(([v,n])=>`<option value="${v}" ${state[id]==v?'selected':''}>${n}</option>`).join('')}</select></label>`
function chips(id,label,items,compact=false){
  const set=`<div class="chipset" role="group" aria-label="${label}">${items.map(([v,n])=>`<button data-action="${id}" data-value="${v}" aria-pressed="${state[id]==v}">${n}</button>`).join('')}</div>`
  return compact?set:`<div class="control"><span>${label}</span>${set}</div>`
}
const next=()=>`<button data-action="next">Next path &nbsp; →</button><span>${state.sample+1} of 24</span>`
const info=x=>`<span class="info">${x}</span>`
function header(i,t,p,st,fl,pl,det){
  for(const [id,v] of Object.entries({index:`Experiment ${i} of 6`,title:t,intro:p,stageTitle:st,predictTitle:fl,plotTitle:pl,detailTitle:det}))setText(id,v)
  $('stage').className=state.page
}
function verdict(text,answer,expl){
  setText('reveal',state.show?'Hide result':text)
  $('reveal').setAttribute('aria-expanded',state.show)
  html('answer',state.show?answer:'')
  $('answer').hidden=!state.show
  html('remark',expl)
}
function poly(){
 const {k,cut,show,log}=state,g=data.grid[k][cut]
 header(1,'Can a magnet predict a polymer?','Two boundary spins and a killed random walk predict the chance that a critical polymer misses an obstacle. Choose a cut, then reveal the path sum.',cuts[cut],'Avoidance forecast',log?'Disagreement in the powers':'Avoidance by mesh size','What is being compared?')
 html('controls',opt('cut','Obstacle',Object.entries(cuts))+chips('k','Mesh size k',[2,3,4,5,6,7,8].map(i=>[i,i]))+info(`${4*k-1} × ${4*k} · ${sep(4*k*(4*k-1))} sites before cutting`))
 html('layer',opt('view','Lattice view',[['path','Sample path'],['occ','Polymer visits'],['magnet','Magnetic response'],['walk','Walk response']],true))
 html('forecast',metric('Walk alone',perc(g.walk_pred),'Green function ratio raised to 5/8')+metric('Magnet alone',perc(g.spin_pred),'Spin correlation ratio raised to 5/4')+large(perc(g.mixed_pred),'Joint prediction · no polymer fit'))
 const gap=(g.mixed_pred-g.R0)*100
 verdict('Reveal the polymer count',metric('Full path sum',perc(g.R0))+`<p>The joint forecast is <b>${fmt(Math.abs(gap))} percentage points ${gap>0?'high':'low'}</b>.</p>`+(g.detuned?`<p>Detuning the path activity to 0.42 gives ${perc(g.detuned)}.</p>`:''),`The path sum includes every self-avoiding route from a to b, weighted by its length. A single drawn route illustrates the model. It never determines the score.`)
 html('switch',chips('log','Chart scale',[[0,'Probability'],[1,'Log defects']],true))
 html('explanation',`<p>Delete the shaded sites. Compare the new and uncut values between the same two endpoints. The walk dies on a missing jump. The magnet has free boundary spins.</p>`+eq(`R<sub>w</sub> = ${fmt(g.Rw,6)} &nbsp; R<sub>1</sub> = ${fmt(g.R1,6)}`)+eq('Joint = R<sub>w</sub><sup>1/4</sup> R<sub>1</sub><sup>3/4</sup>')+`<p>Under the proposed law, R<sub>0</sub><sup>8</sup>, R<sub>w</sub><sup>5</sup> and R<sub>1</sub><sup>10</sup> would approach a common value as k grows. The polymer part remains unproved.</p>`+(show?`<p>The three powers at this size are ${[g.R0**8,g.Rw**5,g.R1**10].map(x=>x.toPrecision(5)).join(', ')} in that order.</p>`:''))
 html('method',`<p>Series A covers the first five cuts. Series B tests six additional shapes and the detuned control. All 77 records come from the uncompressed transfer calculation in comparison.csv. The approximation is the forecast. The polymer score is an exhaustive finite sum evaluated in floating point. The offset-corner case uses its own uncut graph with shifted endpoints. The screen rotates each lattice by a quarter turn, with the original bottom edge at the left.</p><p>Before the cut, the polymer color at a site gives the exact finite probability of visiting it. After the cut this is conditional on avoidance. The magnetic and walk layers show the fractional loss of the uncut two-point observable when that one site alone is removed. Their values need not agree. The color scale uses a square root so that small responses remain visible.</p>`)
 drawHoney()
}
function calculate(q,j){
 const P=27/2*(6391/270000),[A,B,C]=[7540,7710,8100].map(x=>(1+P)*x/8797)
 let z=q*q*A*B*(1+q*C),prob,mean=2+q*C/(1+q*C)
 for(let level=1;level<=j;level++){
   prob=1/(1+z);mean*=2+z/(1+z);z=z*z*(1+z)
 }
 return {mean,prob,z}
}
function rec(){
 const {j,q}=state,base=data.rec[j],r=base.cases[q]
 header(4,'Four readings, one polymer','A three-site magnet and a three-step return predict a polymer on thousands of connected sites. The upper third is the obstacle.',`${sep(base.loc.length)} sites`,'Exact recursive forecast','Avoiding the upper third','From the triangle to the whole graph')
 html('controls',chips('j','Sites in the graph',[1,2,3,4,5].map(i=>[i,sep(9*3**i)]))+chips('q','Link activity q',base.cases.map((u,i)=>[i,fmt(u.q,6)])))
 html('layer',`<span class="meta">One sampled route</span>`)
 const {prob,mean}=calculate(r.q,j)
 html('forecast',metric('Critical activity','0.5351060','Predicted from the four local readings')+metric('Mean triangles visited',fmt(mean,2))+large(perc(prob),'Predicted chance of avoiding the top'))
 verdict('Reveal the graph count',metric('Counted avoidance',perc(r.prob))+`<p>Matches the rational prediction. The independent sum counts ${r.raw.length>18?`a ${r.raw.length}-digit number of routes`:sep(Number(r.raw))+' routes'}.</p>`,'The middle activity is rounded to six decimals. At the exact critical point the avoidance probability is (√5 − 1)/2 at every size shown.')
 html('explanation',`<p>Three spin correlations are 7540/8797, 7710/8797 and 8100/8797. A walker with additional killing on the three unequal bonds returns on step three with probability 6391/270000.</p><p>Multiply each correlation by (1 + 27p/2), where p is the return probability, to recover the three path weights A, B and C.</p>`+eq('Z = q² AB (1 + qC)')+`<p>Combining three larger cells replaces Z by Z²(1 + Z). The chance of missing the third cell is 1/(1 + Z) before that update.</p>`)
 html('method',`<p>The first three-site triangles are rotated before being joined. Each larger group has three outer ports. The displayed routes are drawn by independent conditional choices on the actual expanded graphs. The full graph check in sensor_check.csv used integer arithmetic on every vertex. All 51 test values matched the saved rational digests across this series, including the nine-site calibration tile. Reassembling cells with aligned directions changes the transition. This is a recursive graph, with a distinct microscopic walk rule from the planar experiment.</p>`)
 drawRec()
}
const statMap={mean:['Drop in mean count','mean_drop'],void:['No enclosure ratio','void_ratio'],half:['Half-weight ratio','half_ratio']}
function loopData(k,n=state.fug){return data.nest.find(v=>v.k==k&&v.n==n&&v.case==state.loop)}
function loops(){
 const {k,fug,loop,stat}=state,r=loopData(k),[label,obs]=statMap[stat]
 header(5,'What surrounds the center?','Count the loops enclosing a point. A random walk and a dual magnet predict how that count changes after a cut.',cuts[loop],'Nesting forecasts',label+' by mesh size','From a point to a length scale')
 html('controls',opt('loop','Obstacle',['L','U','wall','twowalls'].map(c=>[c,cuts[c]]))+chips('fug','Loop weight n',[.5,1,1.5,2].map(v=>[v,v]))+chips('k','Mesh size k',[3,4,5,6,7,8].map(i=>[i,i])))
 html('layer',opt('stat','Loop statistic',Object.entries(statMap).map(([a,b])=>[a,b[0]]),true))
 html('forecast',metric('Walk',fmt(r[stat+'_w'],6),'From the return Green function')+metric('Dual magnet',fmt(r[stat+'_i'],6),'From the spin at the probed face')+large(fmt(r[stat+'_w'],5),label+' · walk prediction'))
 verdict('Reveal the loop count',metric('Measured',fmt(r[obs],6))+`<p>The smaller absolute deviation is from the ${Math.abs(r[obs]-r[stat+'_w'])<Math.abs(r[obs]-r[stat+'_i'])?'walk':'dual magnet'}.</p>`,'The exact enumeration uses all disjoint loop configurations. A loop of length ℓ contributes n times x raised to ℓ. These forecasts additionally assume how the innermost loops behave.')
 html('explanation',`<p>The central point is inside a face. Let N be the number of loops around it. A smaller domain changes the distance to the boundary as seen by a diffusing walk.</p><p>The drop in mean uses the uncut value minus the cut value. Each ratio is the new observable divided by its uncut value. No enclosure uses the probability of N = 0. The half-weight statistic averages 2<sup>−N</sup>.</p>`+eq(`κ = ${fmt(4/(1+Math.acos(fug/2)/Math.PI),5)}`)+`<p>This is the proposed continuum loop parameter for n = ${fug}. The data test its predictions, without establishing a scaling limit.</p>`)
 html('method',`<p>The half-box contractions in nesting.csv glue two noncrossing matchings on the middle line. A loop encloses the probe if its number of intersection points to the left is odd. The 120 finite laws include the uncut controls. At n = 1 the expectation of (−1) raised to N equals the dual magnetization exactly. For general n the forecast uses the conformal-radius renewal law. The drawing locates the probe and cut. Its horizontal line is the counting seam.</p>`)
 drawHoney()
}
function sphereRows(){
 return data.sphere.filter(v=>v[0]==state.dim&&cases[state.control][0]==v[3]&&cases[state.control][1]==v[4])
}
function sphere(){
 const {dim,rule,side,control,show}=state,all=sphereRows(),active=all.find(v=>v[1]==side&&v[2]==rule)
 const [,L,,a,b,W,H,leading,z,y]=active
 header(6,'When does the jump rule matter?','Three random walks diffuse at the same large-scale rate. Two return measurements predict the response of a magnet with a global spin constraint.',`Periodic box in ${dim} dimensions`,'Scaled mass prediction','Mass by box size','What survives the change of dimension?')
 html('controls',chips('dim','Dimensions',[[3,'3D'],[4,'4D'],[5,'5D']])+chips('rule','Jump rule',[['A','A'],['B','B'],['C','C']])+opt('side','Box side',all.filter(r=>r[2]===rule).map(v=>[v[1],v[1]]))+opt('control','Temperature offset and field',cases.map(([f,g],i)=>[i,`a = ${f}  ·  b = ${g}`]))+info(sep(side**dim)+' sites'))
 html('layer',`<span class="meta">${['Nearest neighbors','Extra axial jumps','Face diagonals'][rule.charCodeAt(0)-65]}</span>`)
 html('forecast',metric('Integrated return',fmt(W,7),'Excess above uniform occupation')+metric('First time moment',fmt(H,7),'In the finite scaling units')+large(fmt(z,6),'Corrected prediction')+metric('Leading term',fmt(leading,6)))
 verdict('Reveal the magnetic solution',metric('Direct solution',fmt(y,6))+`<p>Relative error ${perc(Math.abs(z/y-1),4)}. The leading estimate misses by ${perc(Math.abs(leading/y-1),4)}.</p>`,'The sensor sets the temperature window. The magnetic solution uses every Fourier mode. Integer intervals verify both roots for the specified finite system.')
 html('explanation',`<p>The spin variance plus the squared mean must equal one. The mass is the positive number that enforces this constraint. The plot uses dimension-specific scaling units.</p><p>Three-dimensional predictions need a correction from long waves. In four dimensions the difference between rules vanishes only logarithmically. In five dimensions the leading mass remembers the rule, even with the same diffusion matrix.</p>`+eq(`Scaled mean = ${b} / mass`)+`<p>The zero field cases have zero finite-box mean. Increasing the temperature offset a increases the inverse temperature. The box is periodic, with no absorbing wall.</p>`)
 html('method',`<p>Rule A jumps to every signed unit neighbor at rate one. Rule B uses unit rate 1/2 and double-step rate 1/8 per direction. Rule C uses unit rate 1/2 and face diagonal rate 1/[4(d−1)]. Their small-wave quadratic coefficient is one. A model with a different diffusion matrix needs a corresponding kernel.</p><p>There are 276 settings in sphere_scores.csv. The improved estimate uses the two measured moments and a finite sum of continuum modes. It is a rigorous lower bound on the scaled mass. The controls and scale factors in the report define the finite-size window. No statement about ordinary three-dimensional polymers follows.</p>`)
 const V=all.filter(r=>r[1]==L)
 html('caption','Each row uses its own walk return to set the control temperature. Select a jump rule above to inspect it.')
 html('graphic',`<h2>Same diffusion, different jumps</h2><div id="sphereChart"></div><table><thead><tr><th>Rule</th><th>Leading</th><th>Corrected</th>${show?'<th>Magnet</th>':''}</tr></thead><tbody>${V.map(v=>`<tr style="color:${v[2]===rule?sea:muted};font-weight:${v[2]===rule?600:400}"><td>${v[2]}</td><td>${fmt(v[7],5)}</td><td>${fmt(v[8],5)}</td>${show?'<td>'+fmt(v[9],5)+'</td>':''}</tr>`).join('')}</tbody></table>`)
 drawJumps()
}

let drawing=null
function surface(){
 const can=$('canvas'),w=can.clientWidth,H=can.clientHeight,d=Math.max(1,Math.min(window.devicePixelRatio||1,3))
 can.width=Math.round(d*w);can.height=Math.round(H*d)
 const c=can.getContext('2d')
 c.setTransform(d,0,0,d,0,0);c.clearRect(0,0,w,H);c.lineCap='round';c.lineJoin='round'
 function segment(x,y,X,Y,color,width=1){
   c.strokeStyle=color;c.lineWidth=width;c.beginPath();c.moveTo(x,y);c.lineTo(X,Y);c.stroke()
 }
 function dot(x,y,r,col,edge='',thick=1){
   c.beginPath();c.arc(x,y,r,0,Math.PI*2);c.fillStyle=col;c.fill()
   if(edge){c.lineWidth=thick;c.strokeStyle=edge;c.stroke()}
 }
 function label(x,y,str,col=ink,sz=14){c.font=`500 ${sz}px -apple-system, sans-serif`;c.textAlign='center';c.textBaseline='middle';c.fillStyle=col;c.fillText(str,x,y)}
 function end(x,y,t,dir){dot(x,y,6,sea,'white',2);label(x+14*dir,y,t,sea,15)}
 return {c,w,H,segment,dot,label,end}
}
function drawHoney(){
 const {k,view,after,sample}=state,lp=state.page==='loops',cut=lp?state.loop:state.cut
 const g=data.grid[k][cut],base=data.grid[k][cut==='crook'?'shiftbase':'full']
 const agent=after&&!lp&&(view==='path'||view==='occ')?g:base
 const {c,w,H,segment,dot,label,end}=surface(),nx=4*k-1,ny=4*k
 const total=nx*ny,S=Math.sqrt(3)/2
 const scale=Math.min((w-56)/(1.5*(ny-1)+.5),(H-32)/((nx-1)*S))
 const at=i=>[w/2+((Math.floor(i/nx)-(ny-1)/2)*1.5+(i%2?-.25:.25))*scale,H/2+(i%nx-(nx-1)/2)*S*scale]
 const kept=i=>{let [a,b]=g.cuts[Math.floor(i/nx)];return i%nx>=a&&i%nx<b}
 const path=!lp&&view==='path'?agent.paths[sample]:[],vis=new Set(path)
 const field=lp||view==='path'?null:agent[view]
 const light=v=>{
  let h=Math.min(1,Math.sqrt(Math.max(0,v)))
  return `rgb(${Math.round(224-218*h)},${Math.round(237-151*h)},${Math.round(234-164*h)})`
 }
 const rel=n=>Math.min(scale*n,3.6)
 // Each removed vertex is represented by its exact triangular Voronoi cell.
 function tile(i,col){
    let [x,y]=at(i),s=scale*1.02
    c.beginPath()
    for(let j=0;j<3;j++){
      const a=(2*j+(i%2?0:1))*Math.PI/3
      const X=x+s*Math.cos(a),Y=y+s*Math.sin(a)
      if(j)c.lineTo(X,Y);else c.moveTo(X,Y)
    }
    c.closePath();c.fillStyle=col;c.fill()
 }
 for(let i=0;i<total;i++)if(!kept(i))tile(i,'#fae5d7')
 for(let i=0;i<total;i++){
   let [x,y]=at(i)
   const edge=j=>segment(x,y,...at(j),kept(i)&&kept(j)?'#a7bab7':'#deb5a0',Math.max(.7,Math.min(1.35,.075*scale)))
   if(i%nx<nx-1)edge(i+1)
   if(i%2===0&&i+nx<total)edge(i+nx)
 }
 const nodes=[]
 for(let i=0;i<total;i++){
   const [x,y]=at(i)
   if(field&&(!after||kept(i)))dot(x,y,Math.min(scale*.432,9),light(field[i]),'white',.5)
   else dot(x,y,Math.min(2.5,.12*scale),kept(i)?'#657e7c':'#c18567')
   if(!lp)nodes.push([x,y,i])
 }
 if(lp){
   const x=w/2,y=H/2+(2*k-(nx-1)/2)*scale*S
   c.setLineDash([3,5]);segment(x,5,x,H-5,ink,1.3);c.setLineDash([])
   dot(x,y,7,sea,'white',2);dot(x,y,2,'white')
   html('caption',key('#cc855f','Removed sites')+' &nbsp; '+key(sea,'Central face')+' &nbsp; Dashed line shows the seam')
   html('actions','')
   drawing=null
   return
 }
 for(let j=1;j<path.length;j++){
    const a=path[j-1],b=path[j]
    segment(...at(a),...at(b),'#fff',rel(.36)+2)
 }
 for(let j=1;j<path.length;j++){
    const a=path[j-1],b=path[j]
    segment(...at(a),...at(b),kept(a)&&kept(b)?sea:rust,Math.min(5,.32*scale))
 }
 end(...at(agent.a),'a',-1);end(...at(agent.b),'b',1)
 const hit=path.filter(i=>!kept(i)).length
 const info=`<span class="meta">${path.length-1} steps</span>`
 const caption=after?'This path was drawn conditional on missing the cut.':hit?`This uncut path visits ${hit} removed ${hit===1?'site':'sites'}.`:'This path in the uncut graph already avoids the obstacle.'
 html('caption',view==='path'?key('#c37b58','Obstacle')+' &nbsp; '+key(sea,'Path')+' &nbsp; '+caption+' '+info:
   (view==='occ'?'Color shows the probability that a polymer visits each site.':'Color shows the fractional response to deleting each site alone in the uncut graph.')+' Darker means larger. Point at a site for its value.')
 const before=chips('after','Condition on deletion',[[0,'Before'],[1,'After']],true)
 html('actions',view==='path'?before+next():view==='occ'?before+'<span>Site visit probability</span>':'<span>Single-site response · uncut domain</span>')
 drawing={nodes,threshold:Math.max(9,scale*.8),kept,agent,base,g,vis,nx}
}
function drawRec(){
 const {j,q,sample}=state,graph=data.rec[j],r=graph.cases[q],path=r.paths[sample],N=graph.loc.length
 const {c,w,H,segment,dot,label,end}=surface()
 const scale=Math.min(w-64,(H-32)*2/Math.sqrt(3)),s=scale/(2**(j+2)-1)
 const xy=graph.loc.map(([x,y])=>[w/2+(x-.5)*scale,H/2+(.25*Math.sqrt(3)-y)*scale])
 const a=w/2,b=H/2-scale*Math.sqrt(3)/4
 c.beginPath();c.moveTo(a,b-10);c.lineTo(a+scale/4+10,H/2+3);c.lineTo(a-scale/4-10,H/2+3);c.closePath()
 c.fillStyle='#fbeade';c.fill()
 for(let [x,y] of graph.edges)segment(...xy[x],...xy[y],Math.min(x,y)>=2*N/3?'#c08d75':'#849c99',Math.max(.7,Math.min(1.4,s*.14)))
 if(j<5)for(let i=0;i<N;i++)dot(...xy[i],Math.min(2.6,.18*s),i>=2*N/3?'#c28161':'#617c79')
 for(let i=1;i<path.length;i++){
   const [x,y]=[path[i-1],path[i]]
   segment(...xy[x],...xy[y],Math.max(x,y)>=2*N/3?rust:sea,Math.min(5,Math.max(1.8,.42*s)))
 }
 end(...xy[path[0]],'a',-1);end(...xy[path[path.length-1]],'b',1)
 const hit=path.some(i=>i>=2*N/3)
 html('caption',`One route visits ${new Set(path.map(i=>Math.floor(i/3))).size} elementary triangles. It ${hit?'enters':'avoids'} the shaded upper third.`)
 html('actions',key('#ca8c6b','Upper third')+next());drawing=null
}
function drawJumps(){
 const width=Math.max(256,$('graphic').clientWidth),H=width<400?156:192
 const styles=[[[1,0]],[[1,0],[2,0]],[[1,0],[1,1]]]
 let content=''
 styles.forEach((v,i)=>{
   const cx=(i+.5)*width/3,cy=H*.43,sp=Math.min(26,width/17),r='ABC'[i],col=state.rule===r?sea:muted
   for(let j=-2;j<=2;j++)for(let k=-2;k<=2;k++)content+=`<circle cx="${cx+j*sp}" cy="${cy+k*sp}" r="1.5" fill="#cad7d4"/>`
   for(const [x,y] of v)for(let j=0;j<4;j++){
     let u=cx+sp*Math.round(x*Math.cos(j*Math.PI/2)-y*Math.sin(j*Math.PI/2)),w=cy+sp*Math.round(x*Math.sin(j*Math.PI/2)+y*Math.cos(j*Math.PI/2))
     content+=`<path d="M${cx},${cy} L${u},${w}" stroke="${col}" stroke-width="${x+y==1?3:1.5}"/><circle cx="${u}" cy="${w}" r="3.2" fill="${col}"/>`
   }
   content+=`<circle cx="${cx}" cy="${cy}" r="5" stroke="white" fill="${col}"/><text x="${cx}" y="${H-12}" font-size="14" text-anchor="middle" fill="${col}">Rule ${r}</text>`
 })
 html('sphereChart',`<svg viewBox="0 0 ${width} ${H}" role="img" aria-label="Allowed jumps in a two-dimensional section">${content}</svg>`)
}
const popcount=i=>{let n=0;while(i){i&=i-1;n++}return n}
const hitNames=mask=>Array.from({length:8},(_,i)=>i+1).filter(i=>mask>>(i-1)&1).join(', ')||'none'
function matches(i,m,rule){
 return rule==='exact'?i===m:rule==='all'?(i&m)===m:!(i&m)
}
function wordTotal(V,m,rule){
 return V.reduce((sum,p,i)=>sum+(matches(i,m,rule)?p:0),0)
}
function wordHist(V){
 const hist=Array(9).fill(0)
 V.forEach((p,i)=>hist[popcount(i)]+=p)
 return hist
}
function words(){
 const {wk,shift,mask,condition,show}=state
 const q=data.words[wk][shift],pred=q.joint
 const hit=key=>wordTotal(q[key],mask,condition)
 const event={exact:'Visit exactly these regions',all:'Visit at least these regions',avoid:'Avoid the selected regions'}[condition]
 const total=hit('joint'),actual=hit('probability')
 const d=pred.reduce((sum,p,j)=>sum+Math.abs(p-q.probability[j]),0)/2
 const mode=pred.map((p,i)=>[p,i]).filter(([p])=>Math.abs(p-Math.max(...pred))<1e-11).map(([p,i])=>i)
 const neg=q.walk.filter(x=>x<0).length
 const measure=x=>perc(x,Math.abs(x)<.001?5:3)
 header(2,'Eight regions, 256 possible outcomes','Mark which parts of the boundary a polymer visits. A magnet and a walk predict the probability of every pattern, including rare combinations.','Select regions','Pattern forecast','How many regions does one path visit?','Why joint prediction matters')
 html('controls',chips('wk','Mesh size k',[2,4,6,8].map(x=>[x,x]))+chips('shift','Top port offset',[[-1,'−1'],[0,'Center'],[1,'+1']])+opt('condition','Event',[['exact','Exact pattern'],['all','At least these'],['avoid','Avoid these']]))
 html('layer',`<span class="meta">${sep((4*wk-1)*4*wk)} sites · k = ${wk}</span>`)
 html('forecast',metric('Walk only',measure(hit('walk')))+metric('Magnet only',measure(hit('magnet')))+metric('Independent hits',measure(hit('independent')),'Same eight predicted individual hit rates')+large(measure(total),'Joint prediction · no polymer fit'))
 verdict('Reveal the pattern probability',metric('Counted',measure(actual))+`<p>Absolute error for this event is <b>${fmt(Math.abs(total-actual)*100,4)} points</b>. Across all 256 patterns the total variation distance is <b>${fmt(d,6)}</b>.</p>`,neg?`The walk-only formula gives ${neg} negative entries in this box. These failures are shown as calculated. The joint forecast is positive in every tested pattern here.`:'Each site belongs to at most one region. Entering it multiple times still scores just one hit.')
 html('explanation',`<p>The graph shows the chance of hitting exactly 0, 1, …, 8 regions. The dashed line marks how many you selected. Your event above can specify the individual regions too.</p><p>Total variation is the largest possible error in the predicted probability of any collection of patterns. It considers all 256 at once.</p><p>The most likely joint forecast${mode.length>1?'s are':' is'} ${mode.map(m=>'['+hitNames(m)+']').join(' and ')}. ${mode.length>1?'A half-turn gives the same geometry.':''}</p>`)
 html('method',`<p>For every subset of the eight regions we deleted it and computed both the free Ising correlation ratio and the killed-walk Green ratio. Raising them to 3/4 and 1/4 and multiplying gives a predicted avoidance probability. Inclusion and exclusion then gives the individual patterns. The independent model multiplies the corresponding single-region probabilities.</p><p>The hidden outcomes were later counted by transferring the bottom and top halves separately, remembering four hits in each half and gluing them at the center. This is a weighted sum over all self-avoiding paths. The display is rotated by a quarter turn. The probes across the top of the screen correspond to the original left edge. The records are in word_forecasts.csv and words.csv. These finite comparisons cannot guarantee positivity for other probes or prove a scaling limit.</p>`)
 drawWords(event)
}
function drawWords(event){
 const {wk:k,shift,mask}=state,{c,w,H,segment,dot,label,end}=surface()
 const nx=4*k-1,ny=4*k,S=Math.sqrt(3)/2
 const scale=Math.min((w-54)/(1.5*(ny-1)+.5),(H-60)/((nx-1)*S))
 const at=i=>[w/2+((Math.floor(i/nx)-(ny-1)/2)*1.5+(i%2?-.25:.25))*scale,H/2+(i%nx-(nx-1)/2)*S*scale]
 const bit=data.sites[k],land=Array.from({length:8},()=>[]),hot=[]
 const color=j=>mask>>j&1?sea:'#c1cfd0'
 for(let i=0;i<nx*ny;i++){
    const j=bit[i]
    if(j<0)continue
    const [x,y]=at(i),s=scale*1.03
    land[j].push(x);hot.push([x,y,j])
    c.beginPath()
    for(let p=0;p<3;p++){
       const t=(2*p+(i%2?0:1))*Math.PI/3,X=x+s*Math.cos(t),Y=y+s*Math.sin(t)
       if(p)c.lineTo(X,Y);else c.moveTo(X,Y)
    }
    c.closePath();c.fillStyle=mask>>j&1?'#8dd6c2':'#e4ebec';c.fill()
 }
 for(let i=0;i<nx*ny;i++){
   const bond=j=>segment(...at(i),...at(j),bit[i]===bit[j]&&bit[i]!==-1?color(bit[i]):'#becbc9',Math.max(.62,Math.min(1.3,.07*scale)))
   if(i%nx<nx-1)bond(i+1)
   if(i%2===0&&i+nx<nx*ny)bond(i+nx)
   dot(...at(i),Math.max(.98,Math.min(2.8,.105*scale)),bit[i]===-1?'#748c89':mask>>bit[i]&1?sea:'#829a9c')
 }
 for(let i=0;i<8;i++){
   const x=land[i].reduce((a,b)=>a+b)/land[i].length,y=i%2?H-12:12
   dot(x,y,11,mask>>i&1?sea:'#e5ebed')
   label(x,y+.4,String(i+1),mask>>i&1?'white':ink,13)
   hot.push([x,y,i])
 }
 end(...at(2*k-1),'a',-1);end(...at(nx*(ny-1)+2*k-1+2*shift),'b',1)
 drawing={regions:hot,tolerance:Math.max(16,scale*.76)}
 html('caption',`<b>${event}</b> · ${hitNames(mask)}<br>Tap the numbered areas or use the controls below.`)
 html('actions',`<div class="wordbuttons" aria-label="Selected regions">${Array.from({length:8},(_,i)=>`<button data-action="bit" data-value="${i}" aria-label="Region ${i+1}" aria-pressed="${!!(mask>>i&1)}">${i+1}</button>`).join('')}</div><button data-action="mask" data-value="0">Clear</button><button data-action="mask" data-value="255">All</button>`)
}

function drawPlot(){
 const {page,show,k,cut,j,q,log,stat,rule,side}=state
 let seq,lines,active,unit='',axis
 if(page==='poly'){
  seq=[2,3,4,5,6,7,8];active=k;axis='Mesh size k'
  const val=r=>seq.map(i=>data.grid[i][cut][r])
  if(log){
    lines=show?[[sea,'Polymer vs walk',val('D_w')],[rust,'Polymer vs magnet',val('D_i')]]:[[muted,'Walk vs magnet',seq.map(i=>5*Math.log(data.grid[i][cut].Rw)-10*Math.log(data.grid[i][cut].R1))]]
    lines.push(['#9baba8','Agreement',seq.map(()=>0)])
  }else{
    unit='%';lines=[[blue,'Walk',val('walk_pred')],[rust,'Magnet',val('spin_pred')],[sea,'Joint',val('mixed_pred')]]
    if(show)lines.push([ink,'Polymer',val('R0')])
  }
 }else if(page==='words'){
   seq=[0,1,2,3,4,5,6,7,8];active=popcount(state.mask);axis='Number of regions hit';unit='%'
   const r=data.words[state.wk][state.shift]
   lines=[[blue,'Independent hits',wordHist(r.independent)],[sea,'Joint forecast',wordHist(r.joint)]]
   if(show)lines.push([rust,'Polymer',wordHist(r.probability)])
 }else if(page==='sides'){
   seq=[4,6,8];active=state.sk;axis='Mesh size k';unit='%'
   const get=name=>seq.map(k=>data.sides[k][state.sj][state.pair][name][state.which])
   lines=[[blue,'Independent sides',get('base')],[sea,'Two-point forecast',get('guess')]]
   if(show)lines.push([rust,'Polymer',get('truth')])
 }else if(page==='rec'){
   seq=[1,2,3,4,5];active=j;axis='Number of sites';unit='%'
   lines=[0,1,2].map(t=>[[blue,sea,rust][t],fmt(data.rec[1].cases[t].q,6),seq.map(i=>calculate(data.rec[i].cases[t].q,i).prob)])
 }else if(page==='loops'){
   seq=[3,4,5,6,7,8];active=k;axis='Mesh size k'
   lines=[[blue,'Walk',seq.map(i=>loopData(i)[stat+'_w'])],[rust,'Dual magnet',seq.map(i=>loopData(i)[stat+'_i'])]]
   if(show)lines.push([sea,'Loop count',seq.map(i=>loopData(i)[statMap[stat][1]])])
 }else{
   const V=sphereRows().filter(r=>r[2]===rule)
   seq=V.map(r=>r[1]);active=side;axis='Box side L'
   lines=[[muted,'Leading',V.map(r=>r[7])],[sea,'Corrected',V.map(r=>r[8])]]
   if(show)lines.push([rust,'Magnet',V.map(r=>r[9])])
 }
 if(unit)for(const a of lines)a[2]=a[2].map(t=>t*100)
 const vals=lines.flatMap(v=>v[2]),W=Math.max(266,$('plot').clientWidth),H=W<370?216:252
 const left=60,right=W-20,base=H-56,top=16
 let low=Math.min(...vals),high=Math.max(...vals),span=high-low||.1
 low-=span*.08;high+=span*.08
 if(unit){low=Math.max(0,low);high=Math.min(100,high)}
 const x=i=>left+(right-left)*(i-seq[0])/(seq.at(-1)-seq[0]),y=v=>base-(base-top)*(v-low)/(high-low)
 const decimals=span<.01?4:span<.1?3:span<4?2:1
 const label=(x,y,v,anchor='middle')=>`<text x="${x}" y="${y}" font-size="12" fill="${muted}" text-anchor="${anchor}">${v}</text>`
 let body=''
 for(let r=0;r<=4;r++){
   const v=low+(high-low)*r/4
   body+=`<path d="M${left},${y(v)}H${right}" stroke="${grid}"/>`+label(left-10,y(v)+4,v.toFixed(decimals)+unit,'end')
 }
 body+=`<path d="M${x(active)},${top}V${base}" stroke="${muted}" stroke-dasharray="3,4"/>`
 let lastX=-100
 for(let i of seq)if(i===seq.at(-1)||((x(i)-lastX>28||W>=700)&&right-x(i)>24)){
   body+=label(x(i),base+20,page==='rec'?sep(9*3**i):i);lastX=x(i)
 }
 body+=label((left+right)/2,H-8,axis)
 for(const [col,name,V] of lines){
   const points=V.map((v,i)=>[x(seq[i]),y(v)])
   body+=`<polyline points="${points.map(p=>p.join(',')).join(' ')}" stroke="${col}" stroke-width="${col===sea?2.8:1.8}" fill="none" stroke-linejoin="round"/>`
   body+=points.map(([X,Y],i)=>`<circle cx="${X}" cy="${Y}" r="${seq[i]===active?4.5:3}" fill="${col}" stroke="white" stroke-width="1"><title>${name}, ${seq[i]} · ${V[i].toPrecision(6)}${unit}</title></circle>`).join('')
 }
 html('plot',`<svg role="img" aria-label="${$('plotTitle').textContent}" viewBox="0 0 ${W} ${H}">${body}</svg>`)
 html('legend',lines.map(([col,t])=>key(col,t)).join(''))
}
function render(){
 const lp=state.page==='loops',sp=state.page==='sphere'
 $('hover').hidden=true
 document.querySelectorAll('[data-page]').forEach(el=>el.setAttribute('aria-pressed',el.dataset.page===state.page))
 $('canvas').hidden=sp;$('graphic').hidden=!sp
 for(const el of ['switch','graphic','actions'])html(el,'')
 const display={poly,words,sides,rec,loops,sphere}[state.page]
 display();drawPlot()
}
function change(id,v){
 if(id==='bit'){state.mask^=1<<Number(v);render();return}
 if(id==='next'){
  state.sample=(state.sample+1)%24
  if(state.page==='poly')drawHoney();else drawRec()
  return
 }
 if(id==='page'&&state.page!==v){
   state.show=false;state.sample=0;state.after=0;state.view='path'
   if(v==='loops'&&state.k<3)state.k=3
 }
 if(typeof state[id]==='number')v=Number(v)
 state[id]=v
 if(['cut','k','q','j','after'].includes(id))state.sample=0
 if(id==='view'&&(v==='magnet'||v==='walk'))state.after=0
 if(id==='dim')state.side=Math.max(...sphereRows().map(v=>v[1]))
 if(id==='cut')state.after=0
 render()
}
document.addEventListener('click',e=>{
 const b=e.target.closest('button');if(!b)return
 let id=b.dataset.action
 if(b.dataset.page){change('page',b.dataset.page);return}
 if(b.id==='reveal'){state.show=!state.show;render();return}
 if(id){
  change(id,b.dataset.value)
  const q='button[data-action="'+id+'"]'+(id==='next'?'':'[data-value="'+b.dataset.value+'"]')
  document.querySelector(q)?.focus({preventScroll:true})
 }
})
document.addEventListener('change',e=>{
 const s=e.target.dataset.select
 if(s){change(s,e.target.value);document.querySelector('[data-select="'+s+'"]')?.focus({preventScroll:true})}
})
$('canvas').addEventListener('click',e=>{
 if(state.page!=='words'||!drawing?.regions)return
 const b=$('canvas').getBoundingClientRect(),x=e.clientX-b.left,y=e.clientY-b.top
 let r=drawing.tolerance,hit=-1
 for(const [X,Y,i] of drawing.regions){const s=Math.hypot(X-x,Y-y);if(s<r){hit=i;r=s}}
 if(hit!==-1)change('bit',hit)
})
$('canvas').addEventListener('pointermove',e=>{
 if(!drawing||state.page!=='poly')return
 const {nodes,threshold,kept,agent,base,nx}=drawing
 const b=$('canvas').getBoundingClientRect(),x=e.clientX-b.left,y=e.clientY-b.top
 let nearest=null,r=threshold
 for(const [u,v,i] of nodes){let z=Math.hypot(u-x,v-y);if(z<r){nearest=i;r=z}}
 const tip=$('hover')
 if(nearest===null){tip.hidden=true;return}
 let v=`Site (${nearest%nx}, ${Math.floor(nearest/nx)})${kept(nearest)?'':' · cut'}<br>`
 if(!state.after||kept(nearest))v+='Polymer visits '+perc(agent.occ[nearest],2)
 else v+='Removed after the cut'
 if(!state.after)v+='<br>Walk loss '+perc(base.walk[nearest],2)+'<br>Magnet loss '+perc(base.magnet[nearest],2)
 tip.innerHTML=v;tip.hidden=false
 tip.style.left=Math.max(0,Math.min(b.width-tip.offsetWidth,x+16))+'px'
 tip.style.top=Math.max(0,Math.min(b.height-tip.offsetHeight,y-tip.offsetHeight-12))+'px'
})
$('canvas').addEventListener('pointerleave',()=>{$('hover').hidden=true})
let previous=0
window.addEventListener('resize',()=>{
 clearTimeout(previous);previous=setTimeout(render,100)
})
render()
