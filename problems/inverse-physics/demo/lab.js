"use strict";
const $ = id=>document.getElementById(id);
const sim=DATA.sim;
const cool="#60d7bd", hot="#f5b66d", light="#d6e5e4", accent="#087567", ink="#233636", mute="#5a6d6d";
const mono='ui-monospace,"SF Mono",Menlo,monospace';
const fmt=(x,n=2)=>Number(x).toFixed(n).replace("-","−");
const pct=x=>fmt(x*100,1)+"%";
const two=x=>String(x).padStart(2,"0");
const rad=Math.PI/180;
const arrow='<svg width="18" height="18" viewBox="0 0 20 20" fill="none" stroke="currentColor" stroke-width="1.5" aria-hidden="true"><path d="M2 10h15m-6-6 6 6-6 6"/></svg>';
const opt=(value,label,active=false)=>'<option value="'+value+'" '+(active?'selected':'')+'>'+label+'</option>';
const select=(id,label,items)=>'<label>'+label+'<select id="'+id+'">'+items.join("")+'</select></label>';
const btn=(id,label,primary=false)=>'<button id="'+id+'"'+(primary?' class="primary"':'')+'>'+label+(primary?arrow:"")+'</button>';
const key=(color,label,line=false)=>'<span><i class="'+(line?'swatch':'dot')+'" style="color:'+color+'"></i>'+label+'</span>';
const grid=(items)=>'<div class="metrics">'+items.map(([a,b])=>'<div>'+a+'<b>'+b+'</b></div>').join("")+'</div>';
const canvas=(id,label)=>'<canvas role="img" aria-label="'+label+'" id="'+id+'"></canvas>';
function title(h,desc,actions){
  return '<div class="intro"><div><h1>'+h+'</h1><p>'+desc+'</p></div><div class="controls">'+actions+'</div></div>';
}
function line(c,x,y,u,v,color,width=1){
  c.beginPath();c.moveTo(x,y);c.lineTo(u,v);c.strokeStyle=color;c.lineWidth=width;c.stroke();
}
function disk(c,x,y,r,fill,stroke,width=1){
  c.beginPath();c.arc(x,y,r,0,Math.PI*2);
  if(fill){c.fillStyle=fill;c.fill()}
  if(stroke){c.strokeStyle=stroke;c.lineWidth=width;c.stroke()}
}
function label(c,txt,x,y,col=mute,align="left",size=12){
  c.font=size+"px "+mono;c.fillStyle=col;c.textAlign=align;c.textBaseline="middle";c.fillText(txt,x,y);
}
function area(id,ratio){
  const el=$(id), w=Math.max(10,el.clientWidth), h=ratio?w*ratio:el.clientHeight;
  const dpr=Math.max(1,Math.min(2.5,window.devicePixelRatio||1));
  el.width=Math.round(w*dpr); el.height=Math.round(h*dpr);
  if(ratio)el.style.height=h+'px';
  const c=el.getContext("2d");
  c.setTransform(dpr,0,0,dpr,0,0);
  return [c,w,h];
}
let draw=()=>{};
function render(html,footer){
  $("screen").innerHTML=html+'<footer><span>'+footer+'</span><span>Runs offline · Inverse Physics</span></footer>';
}
const keys=Object.keys(sim.measured);
const st={id:"northwest-45",policy:"count",port:"full",noise:1,history:[],manual:null,reveal:false,duel:[],fine:false};
const probeNames={C1:"Horizontal",S1:"Vertical",C2:"Four poles",S2:"Diagonal poles",C3:"Six poles",S3:"Rotated six poles"};
function probeLabel(name){
  if(!name)return "No drive";
  if(probeNames[name])return probeNames[name]+" · "+name;
  const b=["C1","S1","C2","S2","C3","S3"];
  return "Mixed · "+b[+name[3]-1]+" + "+b[+name[4]-1];
}
function reset(){
  Object.assign(st,{history:[],reveal:false,duel:[],manual:null});
  tank();
}
function describe(w){
  const a=w.id.split("-");
  return a[0].slice(0,1).toUpperCase()+a[0].slice(1)+" · "+(a[1]==="single"?"one":a[1]+"°");
}
function tiny(ds){
  return '<svg viewBox="-1.1 -1.1 2.2 2.2" aria-hidden="true"><circle cx="0" cy="0" r="1" fill="#f2f6f5" stroke="#a5b5b2" stroke-width=".032"/>'+
    ds.map(([x,y,r])=>'<circle cx="'+x+'" cy="'+(-y)+'" r="'+r+'" fill="#087567"/>').join("")+'</svg>';
}
const paths=new Map();
function streamLines(terms,key){
  if(paths.has(key))return paths.get(key);
  // Contours of the harmonic conjugate of the calibrated empty-tank potential.
  const n=104, s=2/n, grid=new Float64Array((n+1)**2);
  let max=-Infinity,min=Infinity;
  for(let j=0;j<=n;j++)for(let i=0;i<=n;i++){
    const x=-1+i*s,y=1-j*s;
    if(x*x+y*y>1.04){grid[j*(n+1)+i]=NaN;continue}
    let re=0,im=0;
    for(let k=terms.length-1;k>=0;k--){
      const a=re+terms[k][0],b=im+terms[k][1];re=a*x-b*y;im=a*y+b*x;
    }
    grid[j*(n+1)+i]=im;max=Math.max(max,im);min=Math.min(min,im);
  }
  const path=new Path2D();
  for(let j=0;j<n;j++)for(let i=0;i<n;i++){
    const k=j*(n+1)+i;
    const v=[grid[k],grid[k+1],grid[k+n+2],grid[k+n+1]];
    if(v.some(Number.isNaN))continue;
    const dx=[i,i+1,i+1,i], dy=[j,j,j+1,j+1];
    let l=Math.max(0,Math.floor(32*(Math.min(...v)-min)/(max-min)));
    for(;l<32;l++){
      const cut=min+(max-min)*(l+.5)/32;
      if(cut>Math.max(...v))break;
      let seen=0;
      for(let m=0;m<4;m++){
        const b=(m+1)%4;
        if((v[m]>cut)===(v[b]>cut))continue;
        const t=(cut-v[m])/(v[b]-v[m]);
        const x=-1+s*(dx[m]+(dx[b]-dx[m])*t),y=-1+s*(dy[m]+(dy[b]-dy[m])*t);
        if(seen++%2)path.lineTo(x,y);else path.moveTo(x,y);
      }
    }
  }
  paths.set(key,path);return path;
}
function tankChart(worlds,probe,show){
  const [c,w,h]=area("tankMap",1),o=w/2,r=w*.394;
  c.save();c.translate(o,o);
  disk(c,0,0,r,"#172e32","#688184",1.2);
  c.save();c.beginPath();c.arc(0,0,r-.5,0,2*Math.PI);c.clip();
  for(let i=-4;i<=4;i++){
    line(c,-r,i*r/4,r,i*r/4,"#264146");line(c,i*r/4,-r,i*r/4,r,"#264146");
  }
  if(probe){
    c.save();c.scale(r,r);c.lineWidth=.95/r;
    c.strokeStyle="#82b4b677";c.stroke(streamLines(sim.harmonics[st.port][probe.index],st.port+probe.index));c.restore();
  }
  if(show){
    const known=sim.worlds.find(v=>v.id===st.id);
    const ds=known?known.physical:[[-.18,.14,.21,-.6]];
    for(const [x,y,a,q] of ds)disk(c,x*r,-y*r,r*a,q>0?cool:hot,light,1.2);
  } else {
    for(const m of worlds){
      for(const [x,y,a] of m.disks){
        disk(c,x*r,-y*r,r*a,worlds.length===1?cool:worlds.length<5?"#67e1c74d":"#67e1c724",
             worlds.length===1?"#dcfff9":worlds.length<5?"#76e0ca":"#91e3ceaa",worlds.length===1?2:1.3);
      }
    }
  }
  c.restore();
  if(!worlds.length&&!show)label(c,"Outside the library",0,0,light,"center",15);
  const amp=probe?sim.tests[st.port][probe.label]:Array(16).fill(0);
  for(let i=0;i<128;i++){
    const t=-i*Math.PI/64;
    line(c,(r+4)*Math.cos(t),(r+4)*Math.sin(t),(r+(i%4?7:11))*Math.cos(t),(r+(i%4?7:11))*Math.sin(t),"#496368");
  }
  for(let i=0;i<16;i++){
    const t=-i*Math.PI/8,v=amp[i],disabled=st.port==="restricted"&&i>=11;
    const col=disabled?"#456166":Math.abs(v)<1e-8?"#8caaac":v>0?cool:hot;
    c.save();c.rotate(t);
    c.beginPath();c.arc(0,0,r+1,-Math.PI/32,Math.PI/32);c.lineWidth=6;c.strokeStyle=col;c.stroke();
    if(probe&&Math.abs(v)>1e-6)line(c,r-4,0,r-4-Math.abs(v)*r*.25,0,col,3);
    c.restore();
    label(c,String(i+1),(r+24)*Math.cos(t),(r+24)*Math.sin(t),disabled?"#799092":"#d4e5e3","center",w<340?11:12);
  }
  c.restore();
}
function bands(intervals,y=null){
  const [c,w,h]=area("bands");
  const rr=intervals.slice().sort((a,b)=>a.v-b.v);
  if(!rr.length)return;
  const a=Math.min(...rr.map(d=>d.lo),y??Infinity), b=Math.max(...rr.map(d=>d.hi),y??-Infinity);
  const xx=v=>12+(w-24)*(v-a)/(b-a||1);
  for(let i=0;i<=4;i++){
    let x=a+(b-a)*i/4;
    line(c,xx(x),6,xx(x),h-25,"#dce4e2");
    if(i%2===0)label(c,fmt(1000*x,2),xx(x),h-11,mute,i===0?"left":i===4?"right":"center",11);
  }
  rr.forEach((v,k)=>{
    const z=8+(k+.5)*(h-36)/rr.length;
    const color=v.n===1?"#aa561c":accent;
    c.lineCap="round";line(c,xx(v.lo),z,xx(v.hi),z,color,Math.min(7,Math.max(2,70/rr.length)));
    disk(c,xx(v.v),z,1.4,"#203735");
  });
  if(y!=null)line(c,xx(y),3,xx(y),h-22,ink,2);
}
function tank(){
  const tests=Object.keys(sim.tests[st.port]), calib={...sim,noise:sim.noise*st.noise};
  let worlds=sim.worlds, log=[], previous=null;
  for(const action of st.history){
    const p=Decisions.predictions(worlds,st.port,tests.indexOf(action.label),calib);
    const start=worlds.length;
    worlds=Decisions.admit(worlds,p,action.y);
    log.push({start,end:worlds.length,...action});previous={p,...action};
  }
  const used=st.history.map(h=>h.label), ranking=Decisions.rank(worlds,st.port,tests,calib,used);
  const optimum=Decisions.minimax(worlds,ranking,st.fine);
  const expert=st.policy==="count";
  const suggested=expert&&optimum.label?ranking.find(t=>t.label===optimum.label):ranking[0];
  const actual=ranking.find(t=>t.label===st.manual)||suggested;
  const counts=new Set(worlds.map(w=>w.disks.length));
  const empty=!worlds.length, done=!empty&&(st.fine?worlds.length===1:counts.size===1);
  const stalled=!done&&!empty&&(!ranking.length||ranking[0].worst===worlds.length);
  const stage=st.reveal?"Sample revealed":empty?"No candidate fits":done?
    (worlds[0].disks.length===1?"One inclusion":"Two inclusions"):stalled?"The readings overlap":"Choose the next drive";
  const copy=st.reveal?"The filled shape is the independent simulation input. Reset to hide it again.":
    empty?"These readings contradict the conductive disk library. Add a new physical explanation before taking a decision.":
    done? (worlds.length===1?"One candidate remains under the chosen error allowance. Compare it with the simulated object.":"Every remaining model agrees on the count. Their locations or orientations may still differ."):
    stalled?"Every remaining drive admits a shared reply. A smaller error allowance or different access may help.":
    expert&&optimum.label?
    (actual!==suggested?"Manual drive selected. The optimal first choice is "+probeLabel(suggested.label)+".":
    "Within these intervals the decision needs at most "+optimum.cost+" more "+(optimum.cost===1?"probe":"probes")+". This is the smallest worst-case cost in the menu."):
    expert?"Some rivals cannot be separated at this allowance. The suggested probe can still narrow the list.":
    "The greedy choice minimizes the largest number of candidates that one reading could leave. It can miss a faster decision.";
  const summary=st.reveal?"Simulation input":empty?"No match":worlds.length===1?"Reconstruction":"Possible shapes";
  const before=!!previous&&(empty||done||st.reveal);
  const header=title("One inclusion or two?","Probe a conducting tank from its rim. Keep every shape the evidence allows.",
    select("strategy","Planner",[opt("count","Minimax",expert),opt("greedy","Greedy",!expert)])+
    select("sample","Hidden sample",keys.map((k,i)=>opt(i,k==="outside"?"Unknown material":"Tank "+String.fromCharCode(65+i),k===st.id)))+
    select("access","Available electrodes",[opt("full","All 16",st.port==="full"),opt("restricted","11 of 16",st.port==="restricted")])+
    select("noise","Error allowance",[[1,"Standard"],[8,"8× noise"],[50,"50× noise"],[250,"250× noise"]].map(([v,k])=>opt(v,k,v===st.noise))));
  const chart=before?previous.p:actual?.intervals||[];
  const primary=st.reveal?"Next sample":done||empty||stalled?"Reveal sample":"Take measurement";
  const fore=before?'<span class="mono">Measured '+fmt(1000*previous.y,3)+'</span>':
    '<select id="probe" aria-label="Current pattern">'+ranking.map(r=>opt(r.label,probeLabel(r.label)+(r===suggested?" · suggested":""),r===actual)).join("")+'</select>';
  const expected=before?probeLabel(previous.label)+" · "+log.at(-1).start+" → "+worlds.length+" candidates":
    (actual?"At most "+actual.worst+" of "+worlds.length+" would survive this probe":"No unread probes");
  render(header+
    '<div class="layout"><section class="board"><div class="board-head"><h3>'+summary+'</h3><span class="mono">'+(before?"Last":"Proposed")+' drive · '+probeLabel(before?previous.label:actual?.label)+'</span></div>'+
    '<div class="figure">'+canvas("tankMap",summary+" and electrode current pattern")+'</div>'+
    '<div class="board-footer"><div class="legend">'+key(cool,"Current in")+key(hot,"Current out")+key("#80aaa9","Water-only streamlines",true)+'</div>'+
    '<p class="minor" style="margin-top:8px">'+(st.reveal?'Filled disks show the held-out geometry.':"Outlines overlap where models agree. The tank radius is one.")+'</p></div></section>'+
    '<section class="sheet">'+grid([["Probes",log.length],["Candidates",worlds.length],["Counts left",empty?"—":[...counts].sort().join(" or ")]])+
    '<div class="prompt" aria-live="polite"><h2>'+stage+'</h2><p>'+copy+'</p></div>'+
    '<div class="stacked"><div class="row"><h3>'+(before?"Last prediction":"Predicted readings")+'</h3>'+fore+'</div>'+
    '<div class="chart">'+canvas("bands","Power-loss intervals, one line per candidate")+'</div>'+
    '<div class="legend">'+key("#aa561c","One disk",true)+key(accent,"Two disks",true)+'<span class="right minor">Power loss × 1,000</span></div>'+
    '<p class="minor">'+expected+'</p></div>'+
    '<div class="actions">'+btn("advance",primary,true)+btn("undo","Undo")+btn("restart","Reset")+'</div>'+
    (done&&worlds.length>1&&!st.reveal?'<button class="plain" id="fine">Continue to locate the disks</button>':"")+
    '</section></div><div class="details"><div class="row"><h2>Evidence log</h2><span class="minor">Finite-element readings · 25 candidate models</span></div>'+
    (log.length?log.map((e,i)=>'<div class="entry"><span>'+(i+1)+' · '+probeLabel(e.label)+'</span><span class="mono">'+fmt(1000*e.y,4)+' × 10⁻³</span><span>'+e.start+' → '+e.end+' candidates</span></div>').join(""):'<p class="minor gap">The next reading is hidden. Choose a pattern above or try the suggested drive.</p>')+
    '</div><details class="details" id="inspect"><summary>Compare competing explanations ('+worlds.length+')</summary><p>Choose two candidates. The tool looks for a single remaining probe that separates their error intervals. Every drive costs one reading.</p>'+
    '<div class="candidates">'+worlds.map(w=>'<button class="candidate" data-candidate="'+w.id+'">'+tiny(w.disks)+describe(w)+'<span>'+fmt(1000*w[st.port][actual?.index??0],3)+'</span></button>').join("")+'</div>'+
    '<div id="duel">Select two alternatives</div></details>',
    "Simulated readings · Empirical error envelope · Absolute noise bound "+(sim.noise*st.noise).toPrecision(2));
  draw=()=>{
    tankChart(worlds,before?{index:tests.indexOf(previous.label),label:previous.label}:actual,st.reveal);
    bands(chart,before?previous.y:null);
  };
  draw();
  $("strategy").onchange=e=>{st.policy=e.target.value;st.fine=false;reset()};
  $("sample").onchange=e=>{st.id=keys[Number(e.target.value)];st.fine=false;reset()};
  $("noise").onchange=e=>{st.noise=Number(e.target.value);st.fine=false;reset()};
  $("access").onchange=e=>{st.port=e.target.value;st.fine=false;reset()};
  if($("probe"))$("probe").onchange=e=>{st.manual=e.target.value;tank()};
  $("undo").disabled=!log.length&&!st.reveal;
  $("undo").onclick=()=>{if(st.reveal)st.reveal=false;else st.history.pop();st.duel=[];st.manual=null;tank()};
  $("restart").onclick=()=>{st.fine=false;reset()};
  if($("fine"))$("fine").onclick=()=>{st.fine=true;tank()};
  $("advance").onclick=()=>{
    if(st.reveal){st.id=keys[(keys.indexOf(st.id)+1)%keys.length];st.fine=false;reset();return}
    if(done||empty||stalled)st.reveal=true;
    else{
      const y=sim.measured[st.id][st.port][actual.index];
      st.history.push({label:actual.label,y});st.manual=null;st.duel=[];
    }
    tank();
  };
  for(const b of document.querySelectorAll("[data-candidate]"))b.onclick=()=>{
    const id=b.dataset.candidate;
    if(st.duel.includes(id))st.duel=st.duel.filter(a=>a!==id);
    else st.duel=[...st.duel,id].slice(-2);
    for(const v of document.querySelectorAll("[data-candidate]"))v.classList.toggle("chosen",st.duel.includes(v.dataset.candidate));
    const rec=st.duel.length===2?Decisions.separate(ranking,...st.duel):null;
    $("duel").textContent=st.duel.length!==2?"Select two alternatives":rec?
      probeLabel(rec.label)+" separates the two intervals by "+fmt(1000*rec.gap,4)+" × 10⁻³. Cost is one reading.":
      "No remaining drive forces these candidates apart at the current error allowance.";
  };
}
function series(id,lines,opts={}){
  const [c,w,h]=area(id,opts.ratio);
  let x=opts.x||lines[0].values.map((_,i)=>i);
  const all=lines.flatMap(d=>d.values);
  const hi=opts.hi??Math.max(...all),lo=opts.lo??Math.min(...all);
  const range=hi-lo||1, pad=opts.pad||44, dark=!!opts.dark;
  const xx=t=>pad+(t-x[0])/(x.at(-1)-x[0]||1)*(w-pad-16);
  const yy=t=>h-28-(t-lo)/range*(h-48);
  for(let i=0;i<5;i++){
    let v=lo+range*i/4;
    line(c,pad,yy(v),w-16,yy(v),dark?"#365052":"#dbe3df");
    label(c,(opts.ytick||((v)=>fmt(v,1)))(v),pad-8,yy(v),dark?"#afc6c6":mute,"right",11);
  }
  for(let i of [0,1,2,3,4]){
    let u=x[0]+(x.at(-1)-x[0])*i/4;
    label(c,(opts.xtick||((v)=>Math.round(v)))(u),xx(u),h-12,dark?"#afc6c6":mute,i===4?"right":i===0?"left":"center",11);
  }
  for(const item of lines){
    c.strokeStyle=item.color;c.lineWidth=item.width||1.6;c.beginPath();
    item.values.forEach((v,i)=>i?c.lineTo(xx(x[i]),yy(v)):c.moveTo(xx(x[i]),yy(v)));
    c.setLineDash(item.dash||[]);c.stroke();c.setLineDash([]);
  }
  if(opts.cursor!=null){
    let i=opts.cursor; const px=xx(x[i]);
    line(c,px,9,px,h-24,dark?"#eaf5f4":"#4e6364",1.2);
    for(const it of lines)disk(c,px,yy(it.values[i]),4,it.color,dark?"#132326":"#fff",1.4);
  }
}
const res={noise:60,probe:"mixed",index:32};
function resolution(){
  const cert=DATA.finite.continuum_certificate, v=cert[res.probe], curve=DATA.rates.curve;
  let count=res.noise*2, result=v.gap_lo*1e9>count?"Separated":v.gap_hi*1e9<=count?"Overlap":"Bound inconclusive";
  render(title("The hardest pair to resolve","A single disk can imitate two disks with the same total area. The choice of current matters.","")+
  '<div class="layout"><section class="board"><div class="board-head"><h3>One disk against two</h3><span class="minor">Area matched · Conductivity 3</span></div>'+
  canvas("shapes","Two equal-area alternatives, magnified near the center")+
  '<div class="row"><h3>Applied boundary current</h3><span class="minor">One turn around the rim</span></div>'+
  canvas("signal","Normalized sinusoidal drive current")+
  '<div class="legend">'+key(cool,"Unit current profile",true)+'<span>Radius 0.005 · Half-spacing 0.04</span></div></section>'+
  '<section class="sheet"><div class="prompt"><h2>Which probe settles it?</h2><p>Each prediction includes a rigorous bound on omitted harmonics. Change the current or error limit to see whether one reading can distinguish these two objects.</p></div>'+
  '<div class="controls">'+Object.keys(cert).map(k=>'<button data-drive="'+k+'" class="'+(k===res.probe?'on':'')+'">'+({dipole:"Dipole",quadrupole:"Quadrupole",mixed:"Mixed"})[k]+'</button>').join("")+'</div>'+
  '<div class="row"><h3>Power-loss difference</h3><span class="badge">Units of 10⁻⁹</span></div>'+
  '<div class="chart">'+canvas("pulse","Gap and twice the allowed error")+'</div>'+
  '<label><div class="row"><span>Maximum error per reading</span><output id="noiseVal"></output></div><input id="err" type="range" min="0" max="110" value="'+res.noise+'"></label>'+
  '<div aria-live="polite" id="outcome" class="prompt rule"><h2>'+result+'</h2></div></section></div>'+
  '<section class="details split"><div class="stacked"><h2>Why closer can be easier</h2><p>At a larger distance the second spatial moment gives the pair away. At a very short distance each disk strongly alters the current near the other. Between these effects is the hardest split.</p>'+
  '<p>This separate sweep uses radius 0.0016 and conductivity 3. It compares a truncated nonlinear solution with the small-radius formula for the matched disk.</p>'+
  '<label>Half-spacing <output id="half"></output><input id="dist" type="range" min="0" max="'+(curve.length-1)+'" value="'+res.index+'"></label>'+
  '<div id="rateRead" class="mono"></div></div><div>'+canvas("splits","Logarithmic gap curve over half-spacing")+
  '<div class="legend">'+key(accent,"Computed",true)+key("#ab622e","Leading term",true)+'<span>Log scales</span></div></div></section>',
  "Continuum disk model · Order-five rational enclosure · Normalized currents");
  function changed(){
    count=res.noise*2;
    result=v.gap_lo*1e9>count?"Separated":v.gap_hi*1e9<=count?"Overlap":"Bound inconclusive";
    $("outcome").innerHTML='<h2>'+result+'</h2><p>The exact gap lies between '+fmt(v.gap_lo*1e9,3)+' and '+fmt(v.gap_hi*1e9,3)+'. Two errors can account for '+count+'.</p>';
    $("noiseVal").textContent=res.noise+' × 10⁻⁹';
    const [ctx,w]=area("pulse"); const px=x=>4+(w-8)*x/225;
    for(const [i,value,text,color] of [[0,1e9*v.gap_lo,"Guaranteed gap",accent],[1,count,"Two errors","#a95518"]]){
      const h=i*52+20;
      label(ctx,text,4,h,ink);label(ctx,fmt(value,2),w-4,h,ink,"right");
      ctx.fillStyle="#dbe4e2";ctx.fillRect(4,h+14,w-8,8);ctx.fillStyle=color;ctx.fillRect(4,h+14,px(value)-4,8);
    }
  }
  function curvePlot(){
    $("half").textContent=fmt(curve[res.index][0],5);
    $("rateRead").textContent="Computed gap "+curve[res.index][1].toExponential(4);
    series("splits",[{values:curve.map(r=>Math.log10(r[1])),color:accent,width:3},
       {values:curve.map(r=>Math.log10(r[2])),color:"#ab622e",dash:[6,4]}],
       {x:curve.map(r=>Math.log10(r[0])),xtick:x=>fmt(10**x,3),ytick:y=>(10**y).toExponential(0),cursor:res.index,pad:48});
  }
  draw=()=>{
    const [c,w,h]=area("shapes",.38);
    for(let i of [0,1]){
      let cx=w*(.25+.5*i), cy=h*.48, s=w*.205/.05;
      for(let a=0;a<2;a++)line(c,cx-(a?0:w*.21),cy-(a?h*.3:0),cx+(a?0:w*.21),cy+(a?h*.3:0),"#426063");
      if(!i)disk(c,cx,cy,.005*Math.SQRT2*s,hot);
      else for(const j of [-1,1])disk(c,cx+j*.04*s,cy,.005*s,cool);
      label(c,i?"Two disks":"One disk",cx,h-16,light,"center",13);
    }
    const list=Object.entries(v.weights), scale=Math.sqrt(Math.PI*list.reduce((a,[,t])=>a+t*t,0));
    const vals=Array.from({length:181},(_,i)=>list.reduce((s,[l,t])=>s+t*Math.cos(l*i*2*rad),0)/scale);
    series("signal",[{values:vals,color:cool,width:2.4}],{lo:-.8,hi:.8,xtick:t=>Math.round(2*t)+"°",dark:true});
    changed();curvePlot();
  };
  for(const b of document.querySelectorAll("[data-drive]"))b.onclick=()=>{res.probe=b.dataset.drive;resolution()};
  $("err").oninput=e=>{res.noise=+e.target.value;changed()};
  $("dist").oninput=e=>{res.index=+e.target.value;curvePlot()};
  draw();
}
const sound={k:4,theta:180,mode:"plane"};
function waves(){
  const plane=sound.mode==="plane", k=sound.k;
  const heading=plane?"A blind direction":"A different incident field";
  const desc=plane?"Two equal disks are shifted along the incident direction by π/4. At wavenumber 4 the backward measurements agree exactly. Check another receiver or change the frequency.":"A regular radial wave illuminates two concentric sound-soft spheres. At wavenumber 4 the radii differ by π/4. The full complex patterns agree.";
  render(title("What does one wave reveal?","Compare phase-sensitive signals before and after changing the experiment.",
    select("kind","Incident field",[opt("plane","Plane wave · 2D",plane),opt("radial","Radial wave · 3D",!plane)]))+
    '<div class="layout"><section class="board"><div class="board-head"><h3>Complex far field</h3><span class="minor">'+(plane?"Full receiver circle":"Same at all receivers")+'</span></div>'+
    '<div class="figure">'+canvas("polar","Complex far-field trajectories and selected receiver")+'</div><div class="legend">'+key(cool,"Object A",true)+key(hot,"Object B",true)+'<span>Dots mark the receiver</span></div></section>'+
    '<section class="sheet"><div class="prompt"><h2>'+heading+'</h2><p>'+desc+'</p></div>'+
    '<div class="controls">'+[4,4.12].map(f=>'<button data-k="'+f+'" class="'+(k===f?"on":"")+'">k = '+f+'</button>').join("")+'</div>'+
    '<label><div class="row">Receiver direction<output id="angle"></output></div><input id="turn" type="range" min="0" max="359" value="'+sound.theta+'" '+(!plane?"disabled":"")+'></label>'+
    '<div id="phases"></div><div id="finding" class="prompt rule" aria-live="polite"></div>'+
    '<button id="turnSide">'+(plane?"Compare the side receiver":"Return to plane-wave incidence")+'</button></section></div>'+
    '<div class="details split"><div class="stacked"><h2>Where the proof stops</h2><p>A single plane wave measured at every angle gives much more information than one backward signal. The shifted disks differ as complete patterns. The radial example uses a superposition of directions.</p></div>'+
    '<div class="stacked"><h3>What a small frequency change adds</h3><p>If two sound-soft obstacles have identical full patterns at a frequency, their first frequency derivatives differ. The hidden region could sustain a resonant vibration. It could not also support a driven solution forced by that same vibration with zero boundary values.</p></div></div>',
    "Analytic partial waves · The connected C² single-plane-wave question remains open");
  draw=()=>{
    const vals=DATA.waves[String(k)], theta=sound.theta;
    const z=plane?vals:[.57,.57+Math.PI/4].map(r=>[-Math.sin(2*k*r)/(2*k),(1-Math.cos(2*k*r))/(2*k)]);
    const curves=plane?[z,z.map(([a,b],j)=>{
      const s=k*Math.PI/4*(1-Math.cos(j*rad));return [a*Math.cos(s)-b*Math.sin(s),a*Math.sin(s)+b*Math.cos(s)];
    })]:z.map(x=>[x]);
    const u=curves[0][plane?theta:0], v=curves[1][plane?theta:0];
    const d=Math.hypot(u[0]-v[0],u[1]-v[1]);
    $("angle").textContent=plane?theta+"°":"All angles";
    const complex=z=>fmt(z[0],4)+(z[1]<0?" − ":" + ")+fmt(Math.abs(z[1]),4)+"i";
    $("phases").innerHTML=[["Object A",complex(u)],["Object B",complex(v)],["Distance",fmt(d,6)]].map(([a,b])=>'<div class="entry"><span>'+a+'</span><span class="mono">'+b+'</span></div>').join("");
    $("finding").innerHTML='<h2>'+(d<1e-7?"Same reading":"Signals separated")+'</h2><p>'+(plane?
      "The magnitudes agree everywhere. Translation changes the phase, and that change depends on receiver angle.":"At k = 4 the exact slope gap is π/16. Changing k breaks the equality without moving the receiver.")+'</p>';
    const [c,w,h]=area("polar",.73),m=Math.max(...curves.flat().flat().map(Math.abs)), scale=.39*Math.min(w,h)/m;
    const cx=w/2,cy=h/2;
    for(let j=-4;j<=4;j++){
      let y=j*.1*h;
      line(c,16,cy+y,w-16,cy+y,j===0?"#698486":"#294045");
      line(c,cx+y,14,cx+y,h-16,j===0?"#698486":"#294045");
    }
    label(c,"Real",w-12,cy+16,light,"right");label(c,"Imaginary",cx+8,12,light);
    label(c,"0",cx-8,cy+14,light,"right");
    [hot,cool].forEach((color,idx)=>{
      const j=1-idx, arr=curves[j];c.beginPath();
      arr.forEach(([x,y],n)=>n?c.lineTo(cx+x*scale,cy-y*scale):c.moveTo(cx+x*scale,cy-y*scale));
      c.closePath();c.strokeStyle=color;c.lineWidth=2;c.stroke();
      const [x,y]=arr[plane?theta:0];
      line(c,cx,cy,cx+x*scale,cy-y*scale,color,1.3);
      disk(c,cx+x*scale,cy-y*scale,j?8:5,color,"#132326",1.1);
    });
  };
  $("turn").oninput=e=>{sound.theta=+e.target.value;draw()};
  $("kind").onchange=e=>{sound.mode=e.target.value;sound.k=4;sound.theta=180;waves()};
  $("turnSide").onclick=()=>{sound.mode="plane";sound.theta=plane?90:180;sound.k=4;waves()};
  for(const b of document.querySelectorAll("[data-k]"))b.onclick=()=>{sound.k=+b.dataset.k;waves()};
  draw();
}
const real={i:0,strategy:"active"};
function heatmap(id,field,truth){
  const [c,w,h]=area(id,1),o=w/2,r=.445*w;
  const m=80, sheet=document.createElement("canvas");
  sheet.width=sheet.height=m;
  const ctx=sheet.getContext("2d");
  const v=field.map(Math.abs).sort((a,b)=>a-b)[Math.round(.98*field.length)]||1;
  function rgb(x){
    let s=truth?x===1?-1:x===2?1:0:Math.min(1,Math.max(-1,x/v));
    const rgb=s>0?[94,220,191]:[252,180,101];
    return "rgb("+[21,49,53].map((t,i)=>Math.round(t+(rgb[i]-t)*Math.abs(s))).join(",")+")";
  }
  field.forEach((val,k)=>{ctx.fillStyle=rgb(val);ctx.fillRect(k%m,Math.floor(k/m),1,1)});
  c.save();c.beginPath();c.arc(o,o,r,0,2*Math.PI);c.clip();
  c.imageSmoothingEnabled=!truth;c.drawImage(sheet,o-r,o-r,2*r,2*r);c.restore();
  disk(c,o,o,r,null,"#526f73",1.3);
  for(let i=0;i<32;i++){
    let t=i*Math.PI/16;c.beginPath();c.arc(o,o,r+3,t-.049,t+.049);
    c.strokeStyle="#a4b5b5";c.lineWidth=2.4;c.stroke();
  }
}
function water(){
  const idx=real.i,m=DATA.tank.phantoms[idx], active=real.strategy==="active";
  const u=m[active?"active12":"passive12"], p=DATA.lab[idx];
  const rec=DATA.tank_comparison;
  render(title("Inside a real water tank","Reconstruct four Kuopio phantoms from 12 recorded current injections.",
    select("phantom","Water tank",[1,2,3,4].map((n,i)=>opt(i,"Phantom "+n,idx===i)))+
    select("method","Drive selection",[opt("active","Designed",active),opt("passive","Fixed random",!active)]))+
    '<div class="layout"><section class="board"><div class="board-head"><h3>Conductivity change</h3><span class="minor">32 electrodes</span></div>'+
    '<div class="stackarea"><div class="maptile">'+canvas("recon","Recovered continuous conductivity contrast")+'<h3>Reconstruction</h3></div>'+
    '<div class="maptile">'+canvas("known","Supplied phantom label mask")+'<h3>Reference mask</h3></div></div>'+
    '<div class="stacked"><div class="legend">'+key(hot,"Resistive")+key(cool,"Conductive")+'</div>'+
    '<p class="minor">The left map shows a signed estimate on its own scale. The right map uses the challenge labels, shown only after fitting.</p></div></section>'+
    '<section class="sheet"><div class="prompt"><h2>Predict hidden voltages</h2><p>Sixteen injection columns were withheld. Reverse and duplicate drives stayed in the same split. The graph shows changes from water alone.</p></div>'+
    grid([["Injections",12],["Test values",496],["Relative error",pct(u.relative_difference_error)]])+
    '<div class="chart">'+canvas("realPlot","Held-out predicted and measured differential voltages")+'</div>'+
    '<div class="legend">'+key(accent,"Predicted",true)+key("#a85925","Measured",true)+'</div>'+
    '<div class="row rule"><span>Prediction correlation</span><span class="readout">'+fmt(u.voltage_difference_correlation,3)+'</span></div></section></div>'+
    '<div class="details split"><div class="stacked"><h2>How much did design help?</h2><p>The designed drives gave a mean error of '+pct(rec.designed_mean)+' across the four tanks. The average over 128 random sets of 12 drives was '+pct(rec.random_grand_mean)+'. The designed set beat '+rec.designed_lower_mean_count+' of those 128 sets on the four-tank mean.</p>'+
    '<p>The benefit varied. On this phantom, the designed set beat '+rec.designed_better_counts[idx]+' of 128 random sets. The fixed random view above is a separate preset.</p></div>'+
    '<div class="stacked"><h3>Scope of the experiment</h3><p>This is a replay of real measurements. Drive selection used a water reference and a linearized electrode model. It was fixed before the target readings. The reference fit has a '+pct(DATA.tank.reference_residual)+' relative residual.</p>'+
    '<p>The <a href="https://zenodo.org/records/10986692" target="_blank" rel="noopener">KTC 2023 dataset</a> comes from Räsänen and colleagues. These training files came from a pinned <a href="https://github.com/CUQI-DTU/KTC2023-CUQI7/tree/c0e1bc7b286eeaa291b27bf2ef484099012e7abc" target="_blank" rel="noopener">team archive</a>. This display uses rounded voltages and reduced masks under <a href="https://creativecommons.org/licenses/by/4.0/" target="_blank" rel="noopener">CC BY 4.0</a>. Mask alignment can differ from the corrected release.</p></div></div>',
    "Measured data · Kuopio Tomography Challenge 2023 · Local reconstruction");
  draw=()=>{
    heatmap("recon",p[real.strategy],false);heatmap("known",p.truth,true);
    const a=p.held,b=p[active?"pred":"randomPred"];
    const lim=Math.max(...a.map(Math.abs),...b.map(Math.abs));
    series("realPlot",[{values:a,color:"#ad6228",width:1.5},{values:b,color:accent,width:1.15}],
      {lo:-lim,hi:lim,pad:46,ytick:x=>fmt(x,2),xtick:x=>Math.round(x+1)});
  };
  $("phantom").onchange=e=>{real.i=+e.target.value;water()};
  $("method").onchange=e=>{real.strategy=e.target.value;water()};
  draw();
}
const heatTrial={slot:13,profile:"centered",ratio:"low",history:[],manual:null};
function rodPlan(){
  const st=heatTrial,T=DATA.rod,n=T.n,h=1/128;
  const gamma=({low:1/8,wide:1/3,shared:1/2})[st.ratio];
  const known=st.profile==="centered", blocked=gamma===.5, ternary=known&&gamma<.25;
  function band(slot,idx){
    const mid=2*slot-1;
    const p=idx===mid ? .5 : idx<mid?1:0,x=idx/(2*n);
    return [Math.max(0,1-x+p-4*h)-gamma,1-x+p+gamma];
  }
  let alive=Array.from({length:n},(_,j)=>j+1);
  for(const row of st.history)alive=alive.filter(j=>{
    const [a,b]=band(j,row.idx);return row.flux>=a&&row.flux<=b;
  });
  const done=alive.length===1;
  const best=ternary?2*alive[Math.floor(alive.length/2)]-1:2*alive[Math.floor((alive.length-1)/2)];
  const idx=done?2*alive[0]-1:st.manual||best;
  const choices=Array.from({length:2*n-1},(_,i)=>i+1).filter(i=>ternary||i%2===0);
  const rows=[];
  for(const j of alive){
    const [lo,hi]=band(j,idx),mid=2*j-1;
    const side=idx===mid?"At the probe":idx>mid?"To the left":"To the right";
    if(!rows.some(r=>r.side===side))rows.push({lo,hi,side});
  }
  return {n,h,gamma,known,blocked,ternary,alive,done,best,idx,rows,choices};
}
function heat(){
  const st=heatTrial,{n,h,gamma,known,blocked,ternary,alive,done,best,idx,rows,choices}=rodPlan();
  const names=i=>i%2?"Slot "+(i+1)/2:"Gap after "+i/2;
  const log=st.history, last=log.at(-1);
  const adaptive=blocked?"∞":ternary?"3":"4",fixed=blocked?"∞":ternary?"7":"14";
  const titleText=done?"The extra capacity is in slot "+alive[0]:blocked?"All positions can agree":ternary?"One flux, three outcomes":"One flux, two outcomes";
  const desc=done?"Every other slot conflicts with at least one reading. Try the same experiment with a different noise allowance.":blocked?
    "At this noise level a shared answer can keep all fifteen slots alive at every probe. Try it, then lower the error.":
    ternary?"Each possible bump has a known median. A probe through the middle slot can distinguish left, center and right.":"A gap splits the remaining slots in two. The flux reveals how much heat capacity lies to the right.";
  const places=select("heatProfile","Profile",[
    opt("centered","Known median",known),opt("skew","Unknown profile",!known)]);
  const noise=select("heatNoise","Flux error ÷ h",[
    opt("low","± 1/8",gamma===.125),opt("wide","± 1/3",st.ratio==="wide"),opt("shared","± 1/2",blocked)]);
  render(title("Find the hidden store of heat","The rod looks uniform at equilibrium. Warm its left end exponentially, then choose where to measure the heat flow.",places+noise)+
    '<div class="layout"><section class="board"><div class="board-head"><h3>Fifteen possible locations</h3><span class="minor">Rate h = 1/128</span></div>'+
    '<div class="figure">'+canvas("heatMap","Rod with surviving slots, flux probe and each predicted range before the reading")+'</div>'+
    '<div class="legend">'+key(hot,"Possible slot")+key(cool,"Probe")+key("#687c7e","Excluded")+'</div></section>'+
    '<section class="sheet">'+grid([["Readings",log.length],["Possible",alive.length],["Error ÷ h",fmt(gamma,3)]])+
    '<div class="prompt" aria-live="polite"><h2>'+titleText+'</h2><p>'+desc+'</p></div>'+
    (done?"":'<label class="stack">Next flux probe<select id="heatProbe">'+choices.map(i=>opt(i,names(i)+(i===best&&!blocked?" · suggested":""),i===idx)).join("")+'</select></label>'+
      rows.map(r=>'<div class="entry">'+r.side+'<span class="mono">'+fmt(r.lo,3)+' to '+fmt(r.hi,3)+'</span></div>').join("")+
      '<span class="minor">Predicted flux ÷ h, including instrument error. Values rounded for display.</span>')+
    '<div class="actions">'+btn("heatRead",done?"New location":blocked?"Take shared reading":"Measure flux",true)+btn("heatReset","Reset")+'</div></section></div>'+
    '<div class="details split"><div class="stacked"><h2>'+ (blocked?"No guaranteed decision":adaptive+" adaptive or "+fixed+" fixed readings")+'</h2><p>'+
    (blocked?"At any allowed rate and position, the largest possible flux change is h. At ±h/2, all the error intervals have a common point.":"These are worst-case counts for the recommended strategy and the best fixed list. Each probe costs one. Choosing a different probe can require more readings.")+
    '</p><p>Each simulation adds a unit of heat capacity to one slot. The drive is reset for each reading. A differential equation solver supplies the flux. Only integral bounds and the chosen noise level enter the predictions.</p></div>'+
    '<div><h3>Evidence · flux ÷ h</h3>'+(log.length?log.slice().reverse().map(r=>'<div class="entry">'+names(r.idx)+'<span class="mono">'+fmt(r.flux,5)+'</span></div>').join(""):'<p>The first probe is ready. Its predicted ranges appear above.</p>')+'</div></div>',
    "Heat equation · Simulated measurements");
  draw=()=>{
    const [c,w,H]=area("heatMap",null);
    const bar=H*.26, left=18, right=w-18, step=(right-left)/n;
    const probe=left+idx*step/2;
    const xx=z=>left+(z+.55)/3.1*(right-left);
    const pale="#96adae";
    label(c,"HEATED",left,bar-48,hot,"left",10);
    label(c,"INSULATED",right,bar-48,pale,"right",10);
    line(c,left,bar,right,bar,"#516a6c",3);
    for(let l=1;l<=n;l++){
      const col=alive.includes(l)?hot:"#405456",x=left+(l-.5)*step;
      c.fillStyle=col;c.fillRect(x-.33*step,bar-10,.66*step,20);
      if(w>=359||l%2===1||alive.includes(l)&&done)label(c,String(l),x,bar+23,alive.includes(l)?hot:pale,"center",w>=430?12:10);
    }
    if(!done){
      line(c,probe,bar-35,probe,bar+10,cool,2);
      disk(c,probe,bar-30,4,cool);
    }else{
      disk(c,probe,bar,4,"#193234");
    }
    const y0=H*.51;
    line(c,left,y0-18,right,y0-18,"#395053");
    if(done){
      label(c,"SLOT "+two(alive[0])+"  /  LOCATED",w/2,y0+26,hot,"center",16);
      label(c,log.length+" readings",w/2,y0+59,light,"center",13);
      return;
    }
    label(c,"PREDICTED FLUX / h",left,y0,pale,"left",10);
    const y1=H-25;
    const hrow=(y1-y0-9)/3;
    for(let tick=0;tick<=2;tick++){
      const x=xx(tick);
      line(c,x,y0+14,x,y1,"#354d50",1);
      label(c,String(tick),x,y1+12,pale,"center",11);
    }
    rows.forEach((row,i)=>{
      const y=y0+11+(i+.5)*hrow;
      const x=xx(row.lo),u=xx(row.hi);
      line(c,x,y,u,y,i===1?cool:hot,6);
      const txt=row.side==="To the left"?"Left":row.side==="To the right"?"Right":"Here";
      const tail=right-u>=46;
      label(c,txt,tail?u+7:x-7,y,light,tail?"left":"right",11);
    });
    if(last)label(c,"Last  "+fmt(last.flux,3),right,y0,light,"right",10);
  };
  const reset=()=>{st.history=[];st.manual=null;heat()};
  if($("heatProbe"))$("heatProbe").onchange=e=>{st.manual=Number(e.target.value);heat()};
  $("heatProfile").onchange=e=>{st.profile=e.target.value;reset()};
  $("heatNoise").onchange=e=>{st.ratio=e.target.value;reset()};
  $("heatReset").onclick=reset;
  $("heatRead").onclick=()=>{
    if(done){st.slot=st.slot%n+1;reset();return}
    const data=DATA.rod[st.profile].data;
    let flux;
    if(blocked){
      const replies=data.map(r=>r.flux[idx-1]/h);
      flux=(Math.min(...replies)+Math.max(...replies))/2;
    }else{
      flux=data[st.slot-1].flux[idx-1]/h+gamma*(log.length%2===0?1:-1);
    }
    st.history.push({idx,flux});st.manual=null;heat();
  };
  draw();
}

const study={weak:6,n:8,err:.1,log:[],manual:null};
function design(){
  const n=study.n,eps=study.err;
  const v=(i,k)=>(i+8*(k<=i))/(n+8);
  let remaining=Array.from({length:n},(_,i)=>i+1);
  for(const [i,y] of study.log)remaining=remaining.filter(k=>Math.abs(v(i,k)-y)<=eps+1e-14);
  const used=study.log.map(x=>x[0]);
  const suggestion=Math.floor((remaining[0]+remaining.at(-1))/2);
  const tap=study.manual||suggestion;
  const ambiguous=eps>=.25;
  const finished=remaining.length===1;
  const left=v(tap,1),right=v(tap,n);
  const status=finished?"Weak link found":ambiguous?"A shared reply exists":"Choose a voltage tap";
  const sub=finished?"Only resistor "+remaining[0]+" is consistent with every reading.":ambiguous?
    "The two voltage intervals touch or overlap. The midpoint works for every possible position. No sequence can guarantee success.":
    "The suggested tap splits the remaining interval of possible positions in half. The reply determines which side contains the weak link.";
  render(title("When adaptation saves a measurement","Eight series resistors hide one weak link. Read interior voltages with high-impedance taps.",
    select("precision","Absolute error",[opt(.1,"±0.10 V",!ambiguous),opt(.25,"±0.25 V",ambiguous)]))+
    '<div class="layout"><section class="board"><div class="board-head"><h3>Possible weak links</h3><span class="minor">0 V to 1 V</span></div>'+
    '<div class="figure">'+canvas("bench","Eight serial resistors with remaining candidates highlighted")+'</div>'+
    '<div class="legend">'+key(hot,"Possible weak link")+key("#95a7a9","Excluded")+key(cool,"Proposed tap")+'</div></section>'+
    '<section class="sheet">'+grid([["Probes",study.log.length],["Candidates",remaining.length],["Error","±"+fmt(eps)]])+
    '<div class="prompt" aria-live="polite"><h2>'+status+'</h2><p>'+sub+'</p></div>'+
    (finished?"":'<label class="stack">Next probe<select id="tap">'+Array.from({length:7},(_,i)=>i+1).filter(i=>!used.includes(i)||ambiguous)
        .map(i=>opt(i,"Tap "+i+(i===suggestion?" · suggested":""),i===tap)).join("")+'</select></label>'+
      '<div class="entry">Weak link to the left<span class="mono">'+fmt(left,4)+' ± '+fmt(eps)+' V</span></div><div class="entry">Weak link to the right<span class="mono">'+fmt(right,4)+' ± '+fmt(eps)+' V</span></div>')+
    '<div class="actions">'+btn("meter",finished?"Another circuit":ambiguous?"Take shared reading":"Read voltage",true)+btn("resetMeter","Reset")+'</div></section></div>'+
    '<div class="details split"><div class="stacked"><h2>Three adaptive taps or seven fixed taps</h2><p>At ±0.10 V, each tap gives one reliable comparison. Three balanced comparisons determine one position among eight. Any predetermined list missing tap i leaves positions i and i + 1 indistinguishable.</p>'+
    '<p>All normal resistors are 1 Ω. The weak link is 9 Ω. Every test costs one and the terminal voltages stay fixed.</p></div>'+
    '<div><h3>Readings</h3>'+(study.log.length?study.log.map(([i,y])=>'<div class="entry">Tap '+i+'<span class="mono">'+fmt(y,4)+' V</span></div>').join(""):'<p class="minor gap">Choose the next tap to begin</p>')+'</div></div>',
    "Exact finite model · Full decision tree verified in Python");
  draw=()=>{
    const [c,w,h]=area("bench",.62),s=(w-52)/n,y=h/2;
    line(c,26,y,w-26,y,"#708788",1.5);
    for(let i=0;i<n;i++){
      const x=26+i*s, col=remaining.includes(i+1)?hot:"#95a7a9";
      c.fillStyle="#132326";c.fillRect(x+.14*s,y-16,.72*s,32);
      c.beginPath();c.moveTo(x+.14*s,y);
      for(let j=1;j<=6;j++)c.lineTo(x+(.14+.72*j/7)*s,y+9*(-1)**j);
      c.lineTo(x+.86*s,y);c.strokeStyle=col;c.lineWidth=2;c.stroke();
      label(c,String(i+1),x+.5*s,y+40,col,"center",14);
    }
    for(let i=0;i<=n;i++){
      const x=26+i*s;
      disk(c,x,y,3,i===tap&&!finished?cool:light);
      if(i===tap&&!finished){
        line(c,x,y-52,x,y-5,cool,1.6);disk(c,x,y-52,4,cool);label(c,"Tap "+tap,x,y-72,cool,"center",13);
      }
    }
    label(c,"0 V",24,y-28,light,"center");label(c,"1 V",w-24,y-28,light,"center");
  };
  if($("tap"))$("tap").onchange=e=>{study.manual=+e.target.value;design()};
  $("precision").onchange=e=>{study.err=+e.target.value;study.log=[];study.manual=null;design()};
  $("resetMeter").onclick=()=>{study.log=[];study.manual=null;design()};
  $("meter").onclick=()=>{
    if(finished){study.weak=study.weak%8+1;study.log=[]}
    else{
      const value=ambiguous?(left+right)/2:v(tap,study.weak)+.07*Math.cos(tap*5+study.log.length);
      study.log.push([tap,value]);
    }
    study.manual=null;design();
  };
  draw();
}
const scan={body:"withheld",mode:"one",error:0,degree:2,step:30,truth:false};
function reconstruct(){
  const body=DATA.flow[scan.body], current=scan.mode==="flux", settings=DATA.flow.grid;
  const noiseLabels=["No added error","1 part in 10 billion","1 part in 10 million","1 part in 10,000"];
  const index=()=>scan.error*5+scan.degree, base=()=>body.experiments[index()];
  const synopsis=current?"Probe how much of the free region can be traced from a surrounding ring.":"Use the complex sound pattern at 192 receiver angles to locate a hidden wall.";
  render(title("Finding the wall",synopsis,
        select("body","Simulated object",[opt("withheld","Held-out shape",scan.body==="withheld"),opt("calibration","Development shape",scan.body==="calibration")])+
        select("methodW","Measurement",[opt("one","One plane wave",!current),opt("flux","Wave + frequency slope",current)]))+
    '<div class="layout"><section class="board"><div class="board-head"><span>'+(current?"Backward paths":"Estimated boundary")+'</span><span class="mono">k = 4.5</span></div>'+
    '<div class="figure">'+canvas("flowMap","Planar reconstruction in a circle of radius 1.8")+'</div>'+
    '<div class="board-footer"><div class="legend">'+key(cool,current?"Computed paths":"Recovered shape",true)+
    key(hot,current?"Path endpoints":"Receiver ring")+'<span id="checkLegend"></span></div></div></section>'+
    '<section class="sheet"><div class="stacked"><h2>'+(current?"Which paths reach the wall?":"How much detail can we trust?")+'</h2><p>'+
      (current?"The slope gives a current that vanishes at the wall. Follow its paths inward and compare the inferred area with the hidden shape.":"Retain more angular modes to see finer features. At high orders even tiny errors can dominate the reconstruction.")+'</p></div>'+
      (current?'<label><div class="row">Trace duration<output id="flowTime"></output></div><input id="flowStep" type="range" min="1" max="'+body.flux.length+'" value="'+scan.step+'"></label>':
       '<div class="controls">'+select("precisionW","Error relative to peak signal",noiseLabels.map((a,i)=>opt(i,a,i===scan.error)))+'</div><label><div class="row">Highest angular order<output id="degree"></output></div><input id="flowDegree" type="range" min="0" max="4" value="'+scan.degree+'"></label>')+
    '<div id="flowFigures" aria-live="polite"></div><div id="flowReport" class="prompt"></div>'+
    '<button id="flowReveal" class="primary">'+(scan.truth?"Hide the reference":"Reveal the reference")+'</button></section></div>'+
    '<div class="details split"><section class="stacked"><h3>'+(current?"Estimated area still enclosed":"Complex far-field samples")+'</h3>'+
    '<div class="chart">'+canvas("flowPlot",current?"Area enclosed as a function of time":"Real and imaginary far-field samples")+'</div>'+
    '<div class="legend minor">'+(current?key(accent,"Tube integral",true)+(scan.truth?key("#ad6228","Actual area",true):""):key(accent,"Real",true)+key("#ad6228","Imaginary",true))+'</div></section>'+
    '<section class="stacked"><h2>'+(current?"Energy and area differ":"Two independent calculations")+'</h2><p>'+
    (current?"A small amount of missing wave energy can occupy a large area. In the exact continuum, the paths fill the exterior up to a set of zero volume. Truncated harmonics and a finite set of paths can misplace the wall.":"Interior point sources on a separate mesh simulated the measurements. The inverse used cylindrical waves and searched each ray for a low value of the total field. It assumes a single radial wall between radii 0.72 and 1.8.")+
    '</p><p>'+(current?"The trace uses order 16, no added noise and a derivative estimated from four nearby frequencies. The diagram shows every second path out of 256. Duration uses a rescaled time.":"The plot shows the input before adding errors. The inverse receives the perturbed complex samples when error is enabled. The reference boundary only enters the score. The sweep replays saved calculations.")+'</p></section></div>',
    "Independent simulations · No uncertainty certificate for these numerical estimates");
  draw=()=>{
    const [c,w,h]=area("flowMap",.82),cx=w/2,cy=h/2,L=Math.min(w,h)*.447,scale=L/settings.outer;
    const xy=(r,t)=>[cx+scale*r*Math.cos(t),cy-scale*r*Math.sin(t)];
    function wall(arr,color,fill,width,broken=false){
      c.beginPath();arr.forEach((r,i)=>{
        const p=xy(r,Math.PI*2*i/arr.length);i?c.lineTo(...p):c.moveTo(...p);
      });
      c.closePath();if(fill){c.fillStyle=fill;c.fill()}
      if(broken)c.setLineDash([5,4]);c.strokeStyle=color;c.lineWidth=width;c.stroke();c.setLineDash([]);
    }
    for(let i=0;i<12;i++)line(c,cx,cy,...xy(settings.outer,i*Math.PI/6),"#284042",.9);
    for(let i=1;i<=6;i++)disk(c,cx,cy,L*i/6,null,"#355052",.8);
    if(!current){
      wall(base().estimate,cool,"#214a46",2.5);
      for(let j=0;j<192;j++)disk(c,...xy(settings.outer,j*Math.PI/96),w<420?1:1.45,hot);
      $("degree").textContent=String(base().order);
      $("flowFigures").innerHTML=grid([["Receivers","192"],["Modes",2*base().order+1],["Limit hits",base().clipped]]);
      const tip=base().clipped>0?"The estimated wall hits a search limit. These rays are unreliable.":base().amplified_bound>.1?"Measurement error can grow substantially on the inner search circle. Try a smaller cutoff.":"Each dot marks a receiver. Reveal the reference to score all 180 reconstructed radii.";
      $("flowReport").innerHTML=scan.truth?'<h3>Radial error in length units</h3><p>Mean '+base().mean.toPrecision(3)+' · Largest '+base().worst.toPrecision(3)+'</p><p>'+tip+'</p>':'<p>'+tip+'</p>';
      series("flowPlot",[0,1].map(j=>({values:body.measurements.map(a=>a[j]),color:j?"#ad6228":accent})),{xtick:a=>Math.round(a*360/192)+"°"});
    }else{
      const step=scan.step,v=body.flux[step-1];
      for(let j=0;j<body.paths[0][0].length;j++){
        c.beginPath();let p;
        for(let t=0;t<=step;t++){
          const [r,a]=body.paths[t];p=xy(r[j],a[j]);t?c.lineTo(...p):c.moveTo(...p);
        }
        c.strokeStyle="#5dd6be9c";c.lineWidth=1.15;c.stroke();
        disk(c,...p,1.75,hot);
      }
      $("flowTime").textContent=fmt(v.s);
      $("flowFigures").innerHTML=grid([["Traces",256],["Energy",fmt(100*v.production/v.flux,1)+"%"],["Area left",fmt(v.remaining_disk)]]);
      $("flowReport").innerHTML=scan.truth?'<h3>True area '+fmt(body.area,3)+'</h3><p>Area error '+fmt(v.area_error,3)+'. '+(v.inside>0?"A traced point crossed the reference by up to "+fmt(v.inside,4)+" radial units.":"No sampled point crossed the reference.")+'</p>':'<p>Energy is the fraction of total exterior production accounted for by the path integral. Area left is the ring area minus the estimated sweep.</p>';
      let seriesList=[{values:body.flux.map(a=>a.remaining_disk),color:accent,width:2}];
      if(scan.truth)seriesList.push({values:body.flux.map(()=>body.area),color:"#ad6228",dash:[4,4]});
      series("flowPlot",seriesList,{cursor:step-1,x:body.flux.map(a=>a.s),lo:2.5,hi:10.5,xtick:a=>fmt(a,1)});
    }
    if(scan.truth)wall(body.truth,"#ffffff",null,1.65,true);
    $("checkLegend").innerHTML=scan.truth?key("#fff","Reference",true):"";
    label(c,"1.8",cx+L+5,cy,light,"left",10);
    disk(c,cx,cy,2,light);
  };
  $("methodW").onchange=e=>{scan.mode=e.target.value;reconstruct()};
  $("body").onchange=e=>{scan.body=e.target.value;scan.truth=false;reconstruct()};
  $("flowReveal").onclick=()=>{scan.truth=!scan.truth;reconstruct()};
  if(current)$("flowStep").oninput=e=>{scan.step=+e.target.value;draw()};
  else{
    $("flowDegree").oninput=e=>{scan.degree=+e.target.value;draw()};
    $("precisionW").onchange=e=>{scan.error=+e.target.value;draw()};
  }
  draw();
}

const beadState={on:false,position:0,reading:null,hidden:1,eps:.01};
function bead(){
  const st=beadState, sim=DATA.probe.plane, truth=DATA.probe_independent;
  const theta=st.position*sim.angle_step_degrees, trial=sim.placements[st.position];
  const predictions=st.on?trial.readings:sim.local.map(t=>t.baseline);
  const diff=Math.abs(predictions[0]-predictions[1]),gap=diff-2*st.eps;
  const got=st.reading!==null;
  const keep=predictions.map(v=>!got||Math.abs(v-st.reading)<=st.eps+1.e-14);
  const result=!got?(gap>0?"A decisive placement":"Overlapping predictions"):
        keep.every(Boolean)?"Both disks still fit":!keep.some(Boolean)?"No matching disk":"Disk "+(keep[0]?"A":"B")+" identified";
  const explanation=got?"The second solver reports "+fmt(st.reading,6)+". "+(keep.every(Boolean)?"Move the probe to a stronger angle.":"The reading rules out each candidate outside its allowance."):
      !st.on?"Translation changes the phase but leaves these two intensities equal. Adding a small, known scatterer makes their interference measurable.":
      gap>0?"Any reading inside the assumed error allowance now identifies the disk.":"An adversarial error could keep both disks in play. Try the largest gap.";
  render(title("Locate a disk from one receiver","Choose where to place an external acoustic probe. The source and detector stay fixed.",
     select("beadE","Absolute error",[[.01,"± 0.010"],[.025,"± 0.025"],[.04,"± 0.040"]].map(([v,l])=>opt(v,l,st.eps===v))))+
    '<div class="layout"><section class="board"><div class="board-head"><span>Backscatter · 2D</span><span class="mono">'+(st.on?"Probe at "+theta+"°":"Unperturbed")+'</span></div>'+
    '<div class="figure">'+canvas("beadMap","Two candidate disks, the incident wave, and a movable penetrable probe")+'</div>'+
    '<div class="board-footer legend">'+key(hot,"Disk A")+key(cool,"Disk B")+key("#fff","Probe")+'</div></section>'+
    '<section class="sheet">'+grid([["Angles","120"],["Gap",fmt(diff,3)],["Survivors",keep.filter(Boolean).length]])+
    '<div class="controls">'+btn("beadToggle",st.on?"Remove probe":"Place probe")+btn("beadBest","Find largest gap")+'</div>'+
    '<label><div class="row">Probe angle<output>'+theta+'°</output></div><input type="range" id="beadAngle" min="0" max="119" value="'+st.position+'"></label>'+
    '<div>'+predictions.map((v,i)=>'<div class="entry"><span>'+key(i?accent:"#a94b13","Disk "+(i?"B":"A"))+'</span><span class="mono">'+fmt(v-st.eps,5)+' to '+fmt(v+st.eps,5)+'</span></div>').join("")+'</div>'+
    '<div class="prompt" aria-live="polite"><h2>'+result+'</h2><p>'+explanation+'</p></div>'+
    '<div class="controls">'+btn("beadRead",got?"Clear reading":"Read intensity",true)+btn("beadNext","Change sample")+'</div></section></div>'+
    '<div class="details split"><div class="stacked"><h3>Predicted intensities with the probe</h3><div class="chart">'+canvas("beadCurve","Predicted intensity versus probe angle at each disk position")+'</div>'+
    '<div class="legend">'+key("#a94b13","Disk A",true)+key(accent,"Disk B",true)+'</div></div>'+
    '<div class="stacked"><h2>The second interaction</h2><p>At one frequency the field scattered by the probe returns to the obstacle. The change in intensity contains information about the wall. This controlled intervention is an extra experiment.</p>'+
    '<p>Here the candidate disks already have different complex patterns. Predictions use cylindrical harmonics. Readings use a separate fit with point sources and a bounded simulated offset. This screen compares a single placement at a time.</p>'+
    '<p class="minor">Probe radius 0.145 · Scan radius 1.65 · Wavenumber 3.5 · Added potential 7</p></div></div>',
     "Two known positions · The unrestricted unprobed question remains open");
  draw=()=>drawBead();
  function drawBead(){
    const [c,w,h]=area("beadMap",.76),cx=.52*w,cy=.50*h,s=Math.min(w/5.2,h/4.45),rr=sim.point_radius*s;
    // Phase planes at equal phase increments of the incoming field.
    const step=Math.PI*2/sim.k;
    for(let i=-24;i<=24;i++){
      const x=cx+step*i*s/12;
      if(x<0||x>w)continue;
      const v=(1+Math.cos(i*Math.PI/6))/2;
      line(c,x,24,x,h-20,"rgba(104,158,165,"+(.07+.175*v)+")",Math.max(1,step*s/13));
    }
    const l=.20*w;
    for(const y of [.25,.75]){
      const Y=h*y;
      line(c,6,Y,l,Y,light,1.6);line(c,l-6,Y-4,l,Y,light,1.6);line(c,l-6,Y+4,l,Y,light,1.6);
    }
    label(c,"Incident →",7,12,light,"left",11);
    label(c,"← Return",7,h-8,light,"left",11);
    disk(c,cx,cy,rr+1,null,"#56777a",.8);
    for(let i=0;i<120;i++){
      const a=i*Math.PI/60,r=rr+(i%10?5:9);
      line(c,cx+rr*Math.cos(a),cy-rr*Math.sin(a),cx+r*Math.cos(a),cy-r*Math.sin(a),i%10?"#577474":"#a0b9b7",.9);
    }
    const px=cx+rr*Math.cos(theta*rad),py=cy-rr*Math.sin(theta*rad);
    for(let j=0;j<2;j++){
      const col=j?cool:hot, [x,y]=sim.centers[j],u=cx+x*s,v=cy-y*s;
      c.globalAlpha=keep[j]?1:.22;
      if(st.on&&keep[j]){
        c.setLineDash([3,4]);line(c,u,v,px,py,col,1.3);c.setLineDash([]);
      }
      disk(c,u,v,s*sim.disk_radius,j?"#214e48":"#5f422b",col,1.7);
      label(c,j?"B":"A",u,v,"#fff","center",15);
      c.globalAlpha=1;
    }
    if(st.on){
      disk(c,px,py,s*sim.probe_radius+6,"#ffffff20");
      disk(c,px,py,s*sim.probe_radius,"#fff","#132326",1.5);
      disk(c,px-.025*s,py-.026*s,s*.052,"#b2c4c5");
    }
    series("beadCurve",[{values:sim.placements.map(p=>p.readings[0]),color:"#a94b13",width:2},
        {values:sim.placements.map(p=>p.readings[1]),color:accent,width:2}],{
         ytick:v=>fmt(v,2),xtick:v=>Math.round(v*3)+"°",cursor:st.on?st.position:null});
  }
  const refresh=()=>{st.reading=null;bead()};
  $("beadE").onchange=e=>{st.eps=+e.target.value;refresh()};
  $("beadToggle").onclick=()=>{st.on=!st.on;refresh()};
  $("beadBest").onclick=()=>{st.on=true;st.position=sim.best.index;refresh()};
  $("beadNext").onclick=()=>{st.hidden=1-st.hidden;refresh()};
  $("beadRead").onclick=()=>{
    const measured=st.on?truth.placements[st.position].values[st.hidden]:sim.local[st.hidden].baseline;
    st.reading=got?null:measured+.003*Math.sin(1.2+st.position*1.7);
    bead();
  };
  $("beadAngle").onchange=e=>{st.position=+e.target.value;st.on=true;refresh()};
  draw();
}

const portStudy={done:0,view:0};
function strip(){
  const st=portStudy,rec=DATA.strip.checks.find(r=>r.n===8&&r.split===4),n=8,total=rec.powers.length;
  const next=Math.min(total-1,st.done),mask=rec.masks[next],finished=st.done===total;
  const active=i=>mask&&i>=mask[0]&&i<mask[1];
  const disclosure=finished?"Complete terminal response":"Measuring hidden couplings";
  render(title("Recover a network through two wires","One meter and a movable strip reveal how eight boundary sites interact.",
        btn("portReset","Reset"))+
    '<div class="layout"><section class="board"><div class="board-head"><span>'+(finished?"Reconstructed conductances":mask?"Add 0.7 Ω at sites "+(mask[0]+1)+"–"+mask[1]:"Initial unit-current test")+'</span><span class="mono">'+st.done+' / '+total+'</span></div>'+
    '<div class="figure">'+canvas("portMap","An eight-site network grouped under two metal contacts. The strip changes one contiguous set of resistances.")+'</div>'+
    '<div class="board-footer legend">'+key(cool,finished?"Effective connection":"Positive terminal")+key(hot,finished?"Selected site":"Negative terminal")+key("#fff",finished?"Selected links":"Resistance strip")+'</div></section>'+
    '<section class="sheet">'+grid([["Sites",8],["Unknowns",28],["Readings",st.done]])+
    '<div class="prompt"><h2>'+disclosure+'</h2><p>'+(finished?"Every effective pair conductance is recovered. Select a boundary site to inspect the inferred couplings.":"Read one voltage at unit current. Then switch the same resistance onto a new interval of sites. The meter never needs separate leads to those sites.")+'</p></div>'+
    (finished?select("portSite","Inspect couplings from",Array.from({length:8},(_,i)=>opt(i,"Site "+(i+1),st.view===i)))+
      '<div>'+rec.recovered[st.view].map((v,i)=>i===st.view?"":'<div class="entry"><span>Site '+(i+1)+'</span><span class="mono">'+fmt(-v,6)+' S</span></div>').join("")+'</div>':
      '<div class="controls">'+btn("portAdvance",st.done?"Measure next strip":"Measure baseline",true)+btn("portAll","Complete scan")+'</div>'+
      '<div><h3>Latest scalar readings</h3>'+(st.done?rec.powers.slice(0,st.done).map((v,i)=>'<div class="entry"><span>'+(rec.masks[i]?"Sites "+(rec.masks[i][0]+1)+"–"+rec.masks[i][1]:"Baseline")+'</span><span class="mono">'+fmt(v,8)+' V</span></div>').slice(-5).reverse().join(""):'<p class="gap">No measurements yet.</p>')+'</div>')+
    '</section></div><div class="details split"><div class="stacked"><h2>Why 28?</h2><p>A reciprocal response matrix with zero row sums has one independent entry per pair of sites. For eight sites that makes 28. The scan meets that lower bound for any passive network in the stated class, even against adaptive smooth scalar tests.</p></div>'+
    '<div class="stacked"><h2>What stays hidden?</h2><p>Different internal circuits can implement exactly the same terminal response. The links shown are the equivalent connections after eliminating interior nodes. They include the contact effects.</p><p>Replay of an independent graph solve and its numerical inversion. The exact theorem assumes noiseless readings.</p></div></div>',
    "Two-terminal scalar scan · No interior node is measured directly");
  draw=()=>{
    const [c,w,h]=area("portMap",.75),cx=w/2,cy=h/2,scale=Math.min(w,h);
    if(finished){
      const r=scale*.376;
      const at=i=>[cx+r*Math.cos((i*45-112.5)*rad),cy+r*Math.sin((i*45-112.5)*rad)];
      for(const chosen of [false,true])for(let i=0;i<8;i++)for(let j=i+1;j<8;j++){
        if((i===st.view||j===st.view)!==chosen)continue;
        const [x,y]=at(i),[u,v]=at(j);
        line(c,x,y,u,v,chosen?"#ebfaf2":"#418678",Math.max(.6,-rec.recovered[i][j]*scale*.099));
      }
      for(let i=0;i<8;i++){
        const [x,y]=at(i);
        disk(c,x,y,scale*.046,i===st.view?hot:cool,"#132326",1.8);
        label(c,i+1,x,y,ink,"center",13);
      }
    }else{
      const cell=(w-24)/8, xx=i=>12+(i+.5)*cell;
      const top=.27*h,bot=.66*h;
      c.fillStyle="#20393b";c.fillRect(12,bot,w-24,.26*h);
      label(c,"Unknown interior",cx,bot+.135*h,"#e4edeb","center",14);
      for(let i=0;i<n;i++){
        const x=xx(i),x1=xx(i<4?1.5:5.5),col=i<4?cool:hot;
        line(c,x,top,x1,top,col,3);line(c,x,top,x,bot,col,1.2);
        if(active(i)){
          c.fillStyle="#f4faf9"; c.fillRect(x-cell*.415,top+.09*h,cell*.83,.105*h);
          label(c,"+",x,top+.142*h,ink,"center",16);
        }
        disk(c,x,top,4,col);
        disk(c,x,bot,scale*.042,col);
        label(c,i+1,x,bot,ink,"center",12);
      }
      for(let i of [1.5,5.5]){
        const x=xx(i),col=i<4?cool:hot;
        label(c,i<4?"+ 1 A":"− 1 A",x,top-.16*h,col,"center",13);
        line(c,x,top-.1*h,x,top,col,2);
      }
    }
  };
  $("portReset").onclick=()=>{st.done=0;strip()};
  if(finished)$("portSite").onchange=e=>{st.view=+e.target.value;draw();strip()};
  else{
    $("portAdvance").onclick=()=>{st.done++;strip()};
    $("portAll").onclick=()=>{st.done=total;strip()};
  }
  draw();
}


const wallStudy={body:"cove",series:0,show:false,mask:false,tall:false,n:16384};
function outlinePath(c,pts,ink,weight,fill,dash=[]){
  c.beginPath();pts.forEach(([x,y],i)=>i?c.lineTo(x,y):c.moveTo(x,y));
  c.closePath();if(fill){c.fillStyle=fill;c.fill()}
  c.strokeStyle=ink;c.lineWidth=weight;c.setLineDash(dash);c.stroke();c.setLineDash([]);
}
function walls(){
  const v=wallStudy;
  if(v.mask){maskTest();return}
  const record=DATA.shape[v.body], item=record.readings[v.series], values=item.voltages;
  const m=values.length, cut=v.series===5?21:Math.floor((m-1)/2);
  let est;
  try{est=recoverWall(values,cut)}catch(e){
    render(title("Trace could not be fitted",e.message,btn("wallRestore","Reset")),"Numerical inversion stopped.");
    $("wallRestore").onclick=()=>{v.body="cove";v.series=0;walls()};draw=()=>{};return;
  }
  const truth=record.truth;
  // Only the reference display is rotated after the inversion.
  let a=0,b=0;
  if(v.show)truth.forEach(([x,y],i)=>{
    const [u,w]=est.outline[i];a+=x*u+y*w;b+=x*w-y*u;
  });
  const mod=Math.hypot(a,b)||1;
  const aligned=v.show?truth.map(([x,y])=>[(a*x-b*y)/mod,(a*y+b*x)/mod]):[];
  const error=Math.abs(est.area-record.area);
  const side=select("wallTrial","Hidden tank",["pear","cove","six"].map((name,i)=>opt(name,"Trial "+("ABC"[i]),v.body===name)))+
    select("wallCount","Voltage readings",["12 points","24 points","48 points","96 points","192 points","96 · triangle mesh"].map((t,i)=>opt(i,t,v.series===i)));
  render(title("Recover a wall without seeing it","A flexible tape gives arclength around the tank. One sine current produces the measured voltages.",side)+
    '<div class="layout"><section class="board"><div class="board-head"><span>Reconstructed wall</span><span class="mono">Perimeter 2π</span></div>'+
    '<div class="figure">'+canvas("wallMap","Recovered conductor outline from a single sinusoidal drive. Dots mark voltage samples.")+'</div>'+
    '<div class="board-footer legend">'+key(cool,"Computed outline",true)+key("#fff","Voltage samples")+
      (v.show?key(hot,"True wall",true):key("#90a8a8","Equal perimeter disk",true))+'</div></section>'+
    '<section class="sheet">'+grid([["Samples",m],["Current",1],["Area",fmt(est.area,4)]])+
      '<div class="prompt"><h2>'+(v.show?"Difference from truth":"One current, many receivers")+'</h2><p>'+
      (v.show?("The true area is "+fmt(record.area,6)+". The absolute error is "+error.toExponential(2)+". A rotation and translation align the two walls for comparison."):
       "The voltage and the known cosine form a closed curve. The solver finds its conformal angle, then integrates a new curve with the measured lengths.")+
      '</p></div><div class="chart">'+canvas("wallSignal","Voltage difference from a unit disk along the tape")+'</div>'+
      '<div class="controls">'+btn("wallReveal",v.show?"Hide reference":"Reveal reference",true)+btn("wallNext",v.series<4?"More samples":"Start with 12")+'</div>'+
      '<div class="rule stacked"><h3>Can the meter be fooled?</h3><p>Try two shapes with different areas that agree within the noise allowance on an entire family of contact tests.</p>'+
      btn("wallMask","Test a hidden area difference")+'</div></section></div>',
      (v.series===5?"Finite-element":"External source")+" voltages · "+est.iterations+" angle iterations · Numerical fit on a tank with unit conductivity.");
  draw=()=>{
    const [c,w,h]=area("wallMap",.77),cx=w/2,cy=h/2,r=h*.386;
    const fit=arr=>arr.map(([x,y])=>[cx+x*r,cy-y*r]);
    for(let j=0;j<12;j++)line(c,cx,cy,cx+1.2*r*Math.cos(j*Math.PI/6),cy+1.2*r*Math.sin(j*Math.PI/6),"#253c3f");
    for(const s of [.4,.7,1])disk(c,cx,cy,r*s,null,s===1?"#627778":"#2d4548");
    const recovered=fit(est.outline);
    outlinePath(c,recovered,cool,2.2,"rgba(54,180,151,.13)");
    if(v.show)outlinePath(c,fit(aligned),hot,1.7,null,[5,4]);
    for(let j=0;j<m;j++){
      const pt=recovered[Math.round(j*256/m)%256];
      disk(c,pt[0],pt[1],m>60?1.3:2.7,"#f9fdfd");
    }
    const [g,a,b]=area("wallSignal",.42), mid=b*.54;
    label(g,"Voltage minus disk response",9,15,ink,"left",11);
    line(g,12,mid,a-12,mid,"#b8c9c6");
    const wave=values.map((u,i)=>u+Math.sin(i*2*Math.PI/m));
    const scale=b*.275/(Math.max(...wave.map(Math.abs))||1);
    const point=i=>[12+(a-24)*i/m,mid-wave[i%m]*scale];
    for(let j=0;j<m;j++){
      line(g,...point(j),...point(j+1),accent,1.65);
      if(m<49)disk(g,...point(j),2.25,accent);
    }
    label(g,"0",12,b-10,mute,"left",10);label(g,"Arclength",a*.5,b-10,mute,"center",10);label(g,"2π",a-12,b-10,mute,"right",10);
  };
  $("wallCount").onchange=e=>{v.series=+e.target.value;walls()};
  $("wallTrial").onchange=e=>{v.body=e.target.value;v.show=false;walls()};
  $("wallReveal").onclick=()=>{v.show=!v.show;walls()};
  $("wallNext").onclick=()=>{v.series=v.series<4?v.series+1:0;walls()};
  $("wallMask").onclick=()=>{v.mask=true;walls()};
  draw();
}
function maskTest(){
  const v=wallStudy,rec=DATA.masks,row=rec.sequence.find(t=>t.n===v.n),k=v.tall?2:1;
  const first=rec.reference_powers[k], second=row.powers[k],gap=Math.abs(first-second);
  const guaranteed=v.n>=16384;
  const decision=guaranteed?(v.tall?"Separated by one reading":"Every first-step mask can fail"):
                      (gap>.002?"Separated in simulation":"Predicted intervals overlap");
  const explanation=guaranteed?(v.tall?"With twice the added resistance on the entire boundary, the proved gap exceeds 0.010. The two readings can each drift by 0.001 and still stay apart.":"Every possible mask gives a gap below 0.002. Even an adaptive series can receive replies consistent with both tanks."):"Here the intervals use computed values for a full mask. Select at least 16,384 ripples to apply the uniform theorem.";
  render(title("Hide a difference in area","The contacts vary with shape. Each label addresses the same angle in both tanks. The physical length under it is unknown.",
    select("rippleCount","Wall ripples",[4,8,32,256,16384,32768].map(n=>opt(n,n.toLocaleString("en-US"),v.n===n)))+btn("backWall","Single current"))+
    '<div class="layout"><section class="board"><div class="board-head"><span>Two competing tanks</span><span class="mono">Unit conductivity</span></div>'+
    '<div class="figure">'+canvas("maskMap","Reference circle compared with an analytic wall on the same scale. A magnified strip shows the variable contact impedance.")+'</div>'+
    '<div class="board-footer legend">'+key(hot,"Reference circle")+key(cool,"Rippled boundary")+'</div></section>'+
    '<section class="sheet">'+grid([["Area A",fmt(rec.reference_area,3)],["Area B",fmt(row.area,3)],["Error ±","0.001"]])+
    '<div class="prompt"><h2>'+decision+'</h2><p>'+explanation+'</p></div>'+
    '<div><h3>Predicted power at unit current</h3>'+
    '<div class="entry"><span>Reference A</span><span class="mono">'+fmt(first,8)+'</span></div>'+
    '<div class="entry"><span>Rippled B</span><span class="mono">'+fmt(second,8)+'</span></div>'+
    '<div class="entry"><span>Absolute gap</span><span class="mono">'+fmt(gap,8)+'</span></div></div>'+
    '<div class="controls">'+btn("maskDouble",v.tall?"Return to first step":"Double the resistance step",true)+'</div>'+
    '<p class="minor">The selected mask covers both terminals. The plotted values come from a Fourier solver. The uniform bounds follow from separate inequalities.</p></section></div>',
    'Normalized units · Current at two metal terminals · Step '+fmt(rec.step*k,2)+' · Unknown length per angle label.');
  draw=()=>{
    const [c,w,h]=area("maskMap",.74),r=w*.183;
    for(let k=0;k<2;k++){
      const x=w*(k?.755:.245),y=h*.33,col=k?cool:hot;
      disk(c,x,y,r,"rgba(255,255,255,.04)","#42585b");
      const n=v.n,pts=[];
      for(let j=0;j<1024;j++){
        const angle=j*Math.PI/512;
        let u=0,z=0;
        [1,.6,.13,.012,.0004].forEach((coeff,i)=>{
          const order=i*n+1,f=k?coeff/order:(i?0:rec.reference_radius);
          u+=f*Math.cos(order*angle);z+=f*Math.sin(order*angle);
        });
        pts.push([x+r*u,y-r*z]);
      }
      outlinePath(c,pts,col,2,null);
      label(c,k?"Tank B":"Tank A",x,h*.65,col,"center",12);
    }
    line(c,w*.04,h*.71,w*.96,h*.71,"#385154");
    label(c,"Contact impedance · one period",w*.5,h*.78,light,"center",w<350?10:12);
    line(c,.09*w,h*.9,.91*w,h*.9,hot,1.5);
    for(let i=1;i<=160;i++){
      const z=j=>h*(.9-.065*Math.cos(j*Math.PI/80));
      line(c,w*(.09+.82*(i-1)/160),z(i-1),w*(.09+.82*i/160),z(i),cool,2);
    }
  };
  $("maskDouble").onclick=()=>{v.tall=!v.tall;maskTest()};
  $("rippleCount").onchange=e=>{v.n=+e.target.value;maskTest()};
  $("backWall").onclick=()=>{v.mask=false;walls()};
  draw();
}

const echoStudy={state:0,error:0,phase:0};
function scattering(){
  const rec=DATA.ellipses, field=DATA.preview, s=echoStudy, example=rec.ellipses[0], decision=example.decisions[s.error];
  const fit=decision.fit, show=s.state>0, reveal=s.state===2;
  const settings=select("echoNoise","Training error",[0,.0001,.01].map((x,i)=>opt(i,x?("±"+x):"No added error",i===s.error)))+btn("echoReset","Reset");
  const head=["What can twelve readings tell us?","The fit predicts the other directions","The shape, revealed"][s.state];
  const desc=[
    "The wave travels in one direction at a single frequency. Only the 12 marked complex amplitudes enter the fit. The field image is here for context.",
    "Five parameters describe this model. The cloud of further measurements remains hidden. Test the predicted pattern on those 180 directions.",
    "The orange outline is the simulated obstacle. The estimate used 12 directions and an ellipse model. Change the training error to see how the fit moves."
  ][s.state];
  render(title("One wave, one shape?","Recover a hidden sound-soft ellipse and test the prediction on measurements the fit never saw.",settings)+
    '<div class="layout"><section class="board"><div class="board-head"><span>Simulated pressure</span><span class="mono">k = 4.3</span></div>'+
    '<div class="figure">'+canvas("echoField","Time harmonic sound pressure outside the wall. Dots show the twelve measurement directions.")+'</div>'+
    '<div class="board-footer legend">'+key(whiteEcho,"Training directions")+(show?key(cool,"Fitted wall",true):"")+(reveal?key(hot,"Reference",true):"")+'</div>'+
    '<label class="minor">Wave phase <output id="echoDegrees">'+s.phase+'°</output><input id="echoPhase" type="range" min="0" max="360" step="3" value="'+s.phase+'"></label></section>'+
    '<section class="sheet">'+grid([["Training",12],["Held out",180],["Frequencies",1]])+
    '<div class="prompt"><h2>'+head+'</h2><p>'+desc+'</p></div>'+
    '<div class="stacked"><h3>Complex far field</h3><div class="legend">'+key(accent,"Real")+key("#b05218","Imaginary")+'</div>'+
    '<div class="chart">'+canvas("echoResponse","Real and imaginary far-field amplitudes as a function of the receiver angle")+'</div></div>'+
    (show?'<div><div class="entry"><span>Estimated semiaxes</span><span class="mono">'+fmt(fit[2],5)+" × "+fmt(fit[3],5)+'</span></div>'+
    (reveal?'<div class="entry"><span>Held-out RMS error</span><span class="mono">'+decision.holdout_rms.toExponential(3)+'</span></div>':'')+'</div>':'')+
    '<div class="controls">'+btn("echoStep",["Fit the 12 readings","Test 180 predictions","Run again"][s.state],true)+'</div>'+
    '<p class="minor">Replay of a local least-squares fit. Point sources generated the data. The inverse used Mathieu functions. The initial guess was close to the true ellipse.</p></section></div>'+
    '<section class="details"><div class="split"><div class="stacked"><h3>What the theorem guarantees</h3><p>With the complete exact complex pattern, no other smooth sound-soft obstacle with connected exterior has the same response as this ellipse. The proof also covers every ellipsoid in three dimensions.</p></div>'+
    '<div class="stacked"><h3>What the experiment leaves open</h3><p>Twelve samples cannot certify that a general object is elliptical. Whether one exact pattern identifies every pair of connected smooth obstacles is still unresolved here.</p></div></div></section>',
    "Simulated data · Archived fits at three error levels · The phase slider changes the displayed instant only.");
  const training=new Set(rec.train_indices);
  const measurements=rec.first_samples;
  const train=field.train_readings[s.error];
  const get=(i,q)=>training.has(i)?train[rec.train_indices.indexOf(i)][q]:measurements[i][q];
  function plotField(){
    const [c,w,h]=area("echoField",1);
    const span=field.extent, n=field.n, sc=w/(2*span);
    const center=example.truth;
    const pix=(x,y)=>[w/2+sc*x,h/2-sc*y];
    const theta=s.phase*rad, alpha=Math.cos(theta)/field.gain,beta=Math.sin(theta)/field.gain;
    const colors=[[225,134,73],[124,63,40],[20,42,46],[17,120,111],[111,202,175]];
    const palette=Array.from({length:201},(_,i)=>{
      const j=Math.min(3,Math.floor(i/50)),t=i/50-j;
      return 'rgb('+colors[j].map((v,k)=>Math.round(v+(colors[j+1][k]-v)*t)).join(",")+')';
    });
    for(let j=0;j<n;j++)for(let i=0;i<n;i++){
      const k=j*n+i;
      const val=field.real[k]*alpha+field.imaginary[k]*beta;
      c.fillStyle=palette[Math.round(Math.min(200,Math.max(0,100+val*58)))];
      c.fillRect(i*w/n,j*w/n,w/n+.65,w/n+.65);
    }
    function wall(v,color,fill,dash=[]){
      const ps=Array.from({length:241},(_,i)=>{
        const t=i*Math.PI/120,x=v[2]*Math.cos(t),y=v[3]*Math.sin(t);
        return pix(v[0]+x*Math.cos(v[4])-y*Math.sin(v[4]),v[1]+x*Math.sin(v[4])+y*Math.cos(v[4]));
      });
      outlinePath(c,ps,color,2.3,fill,dash);
    }
    // Withhold the central part of the reference field until the reveal.
    if(!reveal){
      disk(c,w/2,h/2,1.83*sc,"#132326","#819391",1);
      if(!show)label(c,"Unknown wall",w/2,h/2,light,"center",12);
    }
    if(show)wall(fit,cool,"#132326");
    if(reveal)wall(center,hot,null,[6,5]);
    for(const i of training){
      const t=i*Math.PI/96;disk(c,...pix(3.35*Math.cos(t),3.35*Math.sin(t)),4.1,whiteEcho,"#132326",1);
    }
  }
  draw=()=>{
    plotField();
    const [c,w,h]=area("echoResponse",.47),mid=h*.47,step=(w-24)/192;
    const val=(k,u)=>[12+k*step,mid-u*h*.147];
    line(c,12,mid,w-12,mid,"#c9d6d4");
    for(let q=0;q<2;q++){
      const col=[accent,"#b05218"][q];
      if(show)for(let k=0;k<192;k++){
        const values=field.prediction[s.error];
        line(c,...val(k,values[k][q]),...val(k+1,values[(k+1)%192][q]),col,1.4);
      }
      for(let k=0;k<192;k++){
        if(training.has(k))disk(c,...val(k,get(k,q)),3.3,"#f5f7f6",col,1.6);
        else if(reveal)disk(c,...val(k,get(k,q)),1.45,col);
      }
    }
    label(c,"0°",12,h-10,mute,"left",10);label(c,"Receiver angle",w/2,h-10,mute,"center",10);label(c,"360°",w-12,h-10,mute,"right",10);
  };
  $("echoNoise").onchange=e=>{s.error=+e.target.value;scattering()};
  $("echoStep").onclick=()=>{s.state=(s.state+1)%3;scattering()};
  $("echoReset").onclick=()=>{s.state=0;s.phase=0;s.error=0;scattering()};
  $("echoPhase").oninput=e=>{s.phase=+e.target.value;$("echoDegrees").textContent=s.phase+"°";plotField()};
  draw();
}
const whiteEcho="#fcfaf3";

// Finite pressure-path replay. The images are run-length encoded grids.
const pathState={id:"02",error:0,revision:false,truth:false};
function maskFromRuns(runs,n){
  const data=new Uint8Array(n*n);
  for(let j=0;j<runs.length;j+=2)data.fill(1,runs[j],runs[j+1]);
  return data;
}
function pathFigures(s){
  const pack=DATA.fronts, n=pack.size, row=pack.cases[s.id].frames[s.error];
  const name=s.revision?"revised":"initial";
  const truth=maskFromRuns(row.truth,n);
  const reach=maskFromRuns(row[name].reached,n);
  const estimate=maskFromRuns(row[name].estimate,n);
  let overlap=0,either=0,area=0,leak=0,count=0;
  for(let j=0;j<truth.length;j++){
    area+=truth[j];count+=estimate[j];
    overlap+=truth[j]&estimate[j];either+=truth[j]|estimate[j];
    leak+=truth[j]&reach[j];
  }
  return {n,truth,reach,estimate,score:overlap/either,fraction:leak/area,count};
}
function passage(){
  const s=pathState, d=pathFigures(s);
  const controls=select("frontCase","Target",Object.keys(DATA.fronts.cases).map(v=>opt(v,v==="pair"?"Two disks":"Shape "+v,v===s.id)))+
    select("frontError","Added error",[opt(0,"10⁻¹⁰",!s.error),opt(1,"10⁻⁷",!!s.error)])+btn("frontReset","Reset");
  const heading=s.truth?(s.id==="pair"?"One component where there should be two":(d.fraction>.1?"The path crossed the wall":"Check the outline")):"Which pixels are solid?";
  const details=s.truth?(s.id==="pair"?"The search joins two separated disks. Good overlap alone would not establish the correct topology.":"Orange marks solid pixels the search incorrectly reached. The dark band may include free space as well as missed material."):"The recorded algorithm starts outside and follows paths through sufficiently strong pressure. It places a disk wherever the search could not reach a neighborhood.";
  const method=s.revision?"Wider guard band":"Original search";
  const level=s.revision?(s.error?"0.080":"0.050"):"0.022";
  const col=s.revision?1:0, summary=DATA.fronts.summary[2*s.error+col];
  render(title("When a path crosses the wall","Reconstruct an unknown outline from 192 complex readings of one wave. Replay the same data with two stopping rules.",controls)+
    '<div class="layout"><section class="board"><div class="board-head"><span>'+method+'</span><span class="mono">k = 4.3</span></div>'+
    '<div class="figure">'+canvas("frontMap","Simulated exterior paths and reconstructed solid with optional true outline")+'</div>'+
    '<div class="board-footer legend">'+key(cool,"Estimated solid")+key("#659292","Reached")+(s.truth?key(hot,"False passage")+key("#ffffff","True wall",true):"")+'</div></section>'+
    '<section class="sheet">'+grid([["Receivers",192],["Cutoff",s.revision&&s.error?15:18],["Threshold",level]])+
    '<div class="prompt"><h2>'+heading+'</h2><p>'+details+'</p></div>'+
    '<div class="controls">'+btn("frontReveal",s.truth?"Hide reference":"Reveal reference",!s.truth)+btn("frontMethod",s.revision?"Use original rule":"Widen the guard band",s.truth&&!s.revision)+'</div>'+
    (s.truth?'<div><div class="entry"><span>Intersection over union</span><span class="mono">'+pct(d.score)+'</span></div>'+
    '<div class="entry"><span>Solid reached in error</span><span class="mono">'+pct(d.fraction)+'</span></div></div>':"")+
    '<div class="stacked"><h3>Across 24 fresh outlines</h3><p>Each line connects two reconstructions of the same noisy wave. Higher overlap is better.</p>'+
    '<div class="chart">'+canvas("frontCurve","Overlap on each of the 24 independent outlines before and after the change")+'</div>'+
    '<p class="minor">'+method+' · mean '+pct(summary.mean)+' · worst '+pct(summary.worst)+'. The disk pair is scored separately.</p></div></section></div>'+
    '<section class="details split"><div class="stacked"><h3>Why widen the band?</h3><p>One narrow opening can make the search treat the inside as free space. The revised rule stops earlier, keeps fewer angular modes at higher noise, and removes a thin outer layer from the estimate.</p></div>'+
    '<div class="stacked"><h3>What the test covers</h3><p>A boundary integral solver produced these new data. An inward Taylor expansion supplied the predictions. This finite shortcut has no coverage guarantee. Some paths enter the solid even after the change.</p></div></section>',
    "Simulated pressure paths · reference data used only for scoring and display");
  draw=()=>{
    const [c,w]=area("frontMap",1),n=d.n,step=w/n;
    c.fillStyle="#14292c";c.fillRect(0,0,w,w);
    for(let y=0;y<n;y++){
      let last=-1,start=0;
      for(let x=0;x<=n;x++){
        const j=y*n+x;
        const kind=x===n?-2:s.truth&&d.truth[j]&&(!d.truth[j-1]||!d.truth[j+1]||!d.truth[j-n]||!d.truth[j+n])?4:
          s.truth&&d.truth[j]&&d.reach[j]?3:d.estimate[j]?2:d.reach[j]?1:0;
        if(kind!==last){
          if(last>0){
            c.fillStyle=["","#365e60",cool,hot,"#fff"][last];
            c.fillRect(start*step,y*step,(x-start)*step+.3,step+.45);
          }
          start=x;last=kind;
        }
      }
    }
    const [g,width,height]=area("frontCurve",.43);
    const left=49,right=width-42,at=x=>height-28-(height-44)*x;
    for(const t of [0,.5,1]){
      line(g,left,at(t),right,at(t),"#ced8d5",1);
      label(g,Math.round(100*t)+"%",left-6,at(t),mute,"right",10);
    }
    for(const [i,q] of DATA.fronts.traces[s.error].entries()){
      const active=s.id!=="pair"&&i===Number(s.id)-1;
      if(active)continue;
      line(g,left,at(q[0]),right,at(q[1]),"#7b989494",1.15);
      for(const j of [0,1])disk(g,j?right:left,at(q[j]),2.1,j?accent:"#ad642c");
    }
    if(s.id!=="pair"){
      const q=DATA.fronts.traces[s.error][Number(s.id)-1];
      line(g,left,at(q[0]),right,at(q[1]),"#162e30",2);
      for(const j of [0,1])disk(g,j?right:left,at(q[j]),4.5,j?accent:"#aa5316","#fff",1);
    }
    label(g,"Original",left,height-10,s.revision?mute:ink,"center",10);
    label(g,"Revised",right,height-10,s.revision?ink:mute,"center",10);
  };
  $("frontCase").onchange=e=>{s.id=e.target.value;passage()};
  $("frontError").onchange=e=>{s.error=+e.target.value;passage()};
  $("frontReveal").onclick=()=>{s.truth=!s.truth;passage()};
  $("frontMethod").onclick=()=>{s.revision=!s.revision;passage()};
  $("frontReset").onclick=()=>{Object.assign(s,{id:"02",error:0,revision:false,truth:false});passage()};
  draw();
}

const crossState={axis:1,level:4,scenario:"scalar",noise:2};
function crossed(){
  const s=crossState, data=DATA.crossed, levels=data.grids[1].records;
  const tensor=s.scenario!=="scalar";
  const row=tensor?data.tensor[s.scenario]:levels[s.level], drive=row.powers[s.axis];
  const eps=[.000001,.00001,.0001,.001,.01][s.noise];
  const gap=Math.max(0,drive.change), succeeds=gap>2*eps;
  const controls=select("crossType","Change",[opt("scalar","Central disk",!tensor),
    opt("constructed_on_this_mesh","Hidden from A",s.scenario==="constructed_on_this_mesh"),
    opt("different_fixed_contacts","Same material, new contacts",s.scenario==="different_fixed_contacts")])+
    select("crossNoise","Power error",[.000001,.00001,.0001,.001,.01].map((x,i)=>opt(i,"±"+x,i===s.noise)));
  const fmtgap=x=>Math.abs(x)<1e-11?"< 10⁻¹¹":x<.0001?x.toExponential(2):fmt(x,6);
  const desc=tensor?"The material changes in a direction perpendicular to the field of drive A with the original contacts. The changed cells are shown in gold. The simulation uses the same mesh for design and evaluation.":"A central region becomes 50% more conductive. The background has two conductivities. They meet along the diagonal lines. Only the selected pair of metal arcs is active.";
  render(title("Which current can see the change?","Separate two states with one real voltage drop. Switch to the perpendicular drive to test what the first one missed.",controls)+
    '<div class="layout"><section class="board"><div class="board-head"><span>Electrical tank</span><span class="mono">Drive '+("AB"[s.axis])+'</span></div>'+
    '<div class="figure">'+canvas("crossMap","Four electrodes in alternating pairs with a central or directional material change")+'</div>'+
    '<div class="legend board-footer">'+key(cool,"Active pair",true)+key("#829492","Insulated",true)+key(hot,"Material change")+'</div>'+
    (tensor?'<p class="minor">Geometry of a directional change · the tensor axes vary across the tank.</p>':'<label class="minor">Changed radius <output>1/'+(2**(s.level+2))+'</output><input id="crossScale" type="range" min="0" max="4" step="1" value="'+s.level+'"></label>')+'</section>'+
    '<section class="sheet"><div class="prompt"><h2>'+(succeeds?"The readings separate":"The intervals overlap")+'</h2><p>'+desc+'</p></div>'+
    '<div><div class="entry"><span>Power change with A</span><span class="mono">'+fmtgap(row.powers[0].change)+'</span></div>'+
    '<div class="entry"><span>Power change with B</span><span class="mono">'+fmtgap(row.powers[1].change)+'</span></div>'+
    '<div class="entry"><span>Required gap</span><span class="mono">&gt; '+fmtgap(2*eps)+'</span></div></div>'+
    '<div class="controls">'+btn("crossFlip","Use drive "+(s.axis?"A":"B"),true)+'</div>'+
    '<div class="stacked"><h3>Possible readings for drive '+("AB"[s.axis])+'</h3>'+
    '<div class="chart">'+canvas("crossBars","Closed observation intervals for the two states on a common scale")+'</div>'+
    '<p class="minor">Independent bounded errors on the two candidate readings. A gap of exactly twice the error admits a common reply.</p></div></section></div>'+
    '<section class="details split"><div class="stacked"><h3>Why two?</h3><p>For a fixed interior increase, the two power changes together bound the largest signal in the full boundary response up to constants. This comparison holds for unknown rough materials with fixed contact impedances. It gives no general image from two numbers.</p></div>'+
    '<div class="stacked"><h3>Contacts can imitate a change</h3><p>Reducing the contact impedance by 15% on the directional example moved the reading by '+fmt(data.tensor.false_change_from_contact_drift,5)+' with no material change. Keep the contacts fixed between readings.</p></div></section>',
    "Switched electrodes · simulated triangular mesh · 35,968 triangles");
  draw=()=>{
    const [c,w,h]=area("crossMap",.9);
    const cx=w/2,cy=h/2,r=h*.392;
    disk(c,cx,cy,r,tensor?"#335555":"#204345","#658080",1.1);
    if(tensor){
      for(let j=-74;j<=74;j++)for(let i=-74;i<=74;i++){
        const x=i/124,y=j/124;
        if(x*x+(y-.07)**2<.55**2&&Math.sin(17*x+9*y)>-.4){
          c.fillStyle=hot;c.fillRect(cx+r*x,cy-r*y,r/124+.5,r/124+.5);
        }
      }
    }else{
      for(const q of [0,Math.PI]){
        c.beginPath();c.moveTo(cx,cy);c.arc(cx,cy,r,q-Math.PI/4,q+Math.PI/4);
        c.closePath();c.fillStyle="#3e6666";c.fill();
      }
      for(const i of [-1,1]){
        label(c,"2",cx+i*r*.57,cy,light,"center",12);
        label(c,"0.5",cx,cy+i*r*.57,light,"center",12);
      }
      disk(c,cx,cy,r*row.radius,hot);
    }
    for(let i=0;i<4;i++){
      const a=i*Math.PI/2;
      c.beginPath();c.arc(cx,cy,r+3,a-Math.PI/8,a+Math.PI/8);
      c.strokeStyle=(i%2===s.axis)?cool:"#829492";c.lineWidth=i%2===s.axis?6:3;c.lineCap="round";c.stroke();
      label(c,"AB"[i%2],cx+(r+19)*Math.cos(a),cy+(r+19)*Math.sin(a),i%2===s.axis?cool:light,"center",12);
    }
    const [g,W,H]=area("crossBars",.41);
    const x=v=>25+(W-50)*(v-drive.after+1.3*eps)/(gap+2.6*eps);
    for(const [i,v] of [drive.before,drive.after].entries()){
      const y=H*(.31+.46*i);
      label(g,["Before","After"][i]+"   "+v.toFixed(7),20,y-17,ink,"left",11);
      line(g,20,y,W-18,y,"#cbd7d5",1);
      const color=i?accent:"#af5921";
      line(g,x(v-eps),y,x(v+eps),y,color,6);
      disk(g,x(v),y,3.3,"#fff",color,1.8);
    }
  };
  if(!tensor)$("crossScale").oninput=e=>{s.level=+e.target.value;crossed()};
  $("crossNoise").onchange=e=>{s.noise=+e.target.value;crossed()};
  $("crossType").onchange=e=>{s.scenario=e.target.value;crossed()};
  $("crossFlip").onclick=()=>{s.axis=1-s.axis;crossed()};
  draw();
}

const fifth={angle:112,error:.02,record:null,hidden:"rival"};
// Eight neighboring observations of the trial field. The paper bounds the
// interpolation remainder, the grid error and the trial-to-physical error.
function fifthPrediction(values,a){
  if(Number.isInteger(a))return values[a];
  const j=Math.floor(a),u=a-j,y=[0,0];
  for(let n=-3;n<=4;n++){
    let weight=1;
    for(let m=-3;m<=4;m++)if(m!==n)weight*=(u-m)/(n-m);
    const sample=values[(j+n+360)%360];
    y[0]+=weight*sample[0];y[1]+=weight*sample[1];
  }
  return y;
}
function fifthState(a=fifth.angle,error=fifth.error){
  const t=DATA.twins,known=t.first_angles.includes(a);
  const gap=(u,v)=>Math.hypot(u[0]-v[0],u[1]-v[1]);
  const distances=t.disk.map((u,i)=>t.first_angles.includes(i)?0:gap(u,t.rival[i]));
  const best=distances.indexOf(Math.max(...distances));
  const disk=fifthPrediction(t.disk,a), rival=fifthPrediction(t.rival,a);
  const d=known?0:gap(disk,rival),radius=t.display_radius;
  const robust=d-2*radius>2*error;
  const overlap=known||d+2*radius<=2*error;
  return {known,d,best,distances,robust,overlap,disk,rival};
}
function fifthDraw(){
  const t=DATA.twins, a=fifth.angle, status=fifthState(), rec=fifth.record;
  const [c,w,H]=area("fifthMap"), y=H*.38,x=w/2;
  const R=Math.min(w*.36,H*.283),scale=R/1.31;
  const pt=(i,r)=>[x+r*Math.cos(i*rad),y-r*Math.sin(i*rad)];
  function path(points,color,width,fill){
    c.beginPath();c.moveTo(...points[0]);
    points.slice(1).forEach(z=>c.lineTo(...z));
    c.closePath();
    if(fill){c.fillStyle=fill;c.fill()}
    c.strokeStyle=color;c.lineWidth=width;c.stroke();
  }
  const show=rec&&rec.separates;
  const diskOn=!show||rec.id==="disk", otherOn=!show||rec.id==="rival";
  for(let i=0;i<360;i+=5){
    line(c,...pt(i,R*.96),...pt(i,R*(i%30===0?1.04:.995)),i%30===0?"#658082":"#42595a",1);
  }
  line(c,x-R*.92,y,x+R*.92,y,"#385052",.8);
  line(c,x,y-R*.92,x,y+R*.92,"#385052",.8);
  for(const offset of [-11,0,11]){
    const l=x-R*1.14, u=y+offset;
    line(c,l-18,u,l,u,"#899f9f",1);
    line(c,l-4,u-2,l,u,"#899f9f",1);line(c,l-4,u+2,l,u,"#899f9f",1);
  }
  const shape=t.outline.map(([u,v])=>[x+scale*u,y-scale*v]);
  path(shape,otherOn?hot:"#43595a",otherOn?2.3:1,otherOn?"rgba(244,175,92,.10)":null);
  disk(c,x,y,scale*.8,diskOn?"rgba(89,212,191,.085)":null,diskOn?cool:"#43595a",diskOn?2:1);
  for(const i of t.first_angles){
    disk(c,...pt(i,R),3.3,"#c9d8d6");
    label(c,i+"°",...pt(i,R+17),light,"center",w>350?11:9);
  }
  const col=status.robust?"#ffe19e":"#e2d9bc";
  line(c,...pt(a,R*.78),...pt(a,R*1.10),col,1.6);
  disk(c,...pt(a,R),6,"#132326",col,2.3);
  disk(c,...pt(a,R),2,col);
  label(c,a+"°",5,12,col,"left",16);
  const left=14,right=w-14, low=H-24, high=H*.756;
  const xx=i=>left+(right-left)*i/360;
  const yy=d=>low-(low-high)*d/.065;
  label(c,"PREDICTED GAP",left,high-12,"#acc0c0","left",10);
  label(c,"2 × ERROR",right,high-12,hot,"right",10);
  line(c,left,low,right,low,"#526c6e");
  for(let j=0;j<360;j++){
    line(c,xx(j),yy(status.distances[j]),xx(j+1),yy(status.distances[(j+1)%360]),cool,1.6);
  }
  c.setLineDash([5,4]);
  line(c,left,yy(2*fifth.error),right,yy(2*fifth.error),hot,1.1);
  c.setLineDash([]);
  for(let i=0;i<=360;i+=90)label(c,i+"°",xx(i),low+14,light,i===0?"left":i===360?"right":"center",10);
  line(c,xx(a),low,xx(a),yy(status.d),col,1);
  disk(c,xx(a),yy(status.d),4.2,col,"#132326",1);
  for(const i of t.first_angles)disk(c,xx(i),low,2.5,light);
}
function amplitudeText(pair){
  return fmt(pair[0],5)+(pair[1]<0?" − ":" + ")+fmt(Math.abs(pair[1]),5)+"i";
}
function twins(){
  const t=DATA.twins, r=fifth.record, a=fifth.angle, s=fifthState();
  const shared=r&&!r.separates;
  const headline=r?(shared?"Both walls still fit":r.id==="disk"?"The disk survives":"The second wall survives"):
      s.known?"Exactly the same response":s.robust?"The error disks are disjoint":s.overlap?"One answer can fit both":"Too close for this check";
  const detail=r?(shared?"The simulated reply lies inside both error disks. Change the angle or reduce the error to try again.":"The reply falls outside the other wall’s entire allowed error disk. The conclusion is limited to this pair."):
      s.known?"This is one of the four angles where the proof guarantees equal complex values. Extra precision here cannot settle the choice.":
      s.robust?"The gap exceeds twice the permitted error, including the allowance for the displayed approximations. A single reading here resolves this pair.":
      s.overlap?"Both predictions can explain their midpoint. Look for a higher peak on the gap curve or lower the error.":"The rounding allowance overlaps the separation threshold. Choose another direction.";
  const errorChoice=select("twinError","Absolute error",[.005,.02,.026,.026945,.03].map(v=>opt(v,"± "+fmt(v,v===.026945?6:3),fifth.error===v)));
  render(title("Four identical readings. Where next?","A disk and a different, strictly convex wall agree at four angles. Choose one more receiver without changing the incoming wave.",errorChoice)+
    '<div class="layout"><section class="board"><div class="board-head"><h3>Two possible walls</h3><span class="minor">One wave · k = 3.5</span></div>'+
    '<div class="figure">'+canvas("fifthMap","Two walls and four matching receiver angles, a proposed fifth receiver and the gap between complex responses by angle")+'</div>'+
    '<div class="legend">'+key(cool,"Disk",true)+key(hot,"Second wall",true)+key(light,"Equal readings")+key("#ffe19e","Proposed angle")+'</div></section>'+
    '<section class="sheet">'+grid([["Readings",r?5:4],["Possible",r&&r.separates?1:2],["Gap",'<span id="twinGap">'+fmt(s.d,7)+'</span>']])+
    '<div id="twinPrompt" class="prompt" aria-live="polite"><h2>'+headline+'</h2><p>'+detail+'</p></div>'+
    '<label class="stack"><span id="twinValue">Receiver angle · '+a+'°</span><input aria-label="Receiver angle in degrees" id="twinRange" type="range" min="0" max="359" step="1" value="'+Math.round(a)+'"></label>'+
    '<div><div class="entry">Disk<span id="twinDisk" class="mono">'+amplitudeText(s.disk)+'</span></div>'+
    '<div class="entry">Second wall<span id="twinRival" class="mono">'+amplitudeText(s.rival)+'</span></div>'+
    (r?'<div id="twinLast" class="entry"><b>Reading</b><span class="mono">'+amplitudeText(r.reply)+'</span></div>':'')+'</div>'+
    '<div class="actions">'+btn("twinBest","Best whole degree")+btn("twinFine","Fine placement")+btn("twinRead",r?"New trial":"Read receiver",true)+'</div></section></div>'+
    '<div class="details split"><div class="stacked"><h2>Why four angles can mislead</h2><p>The rival encloses over 7.448% more area. Its wall reaches more than 0.188 beyond a disk of radius 0.8. A fixed-point proof with integer bounds guarantees a shape near the orange outline that matches all four readings exactly.</p>'+
    '<p>Try ±0.026945. Every whole degree can give an ambiguous reply. Fine placement at 337.78125° separates the pair and comes within 0.000000202 of the largest possible gap.</p><p>Predictions are simulated. The lab allows 0.0000001 error per prediction before display rounding. Fine placement uses eight neighboring values. The proof bounds the error between samples.</p></div>'+
    '<div><h3>Shared first measurements</h3>'+t.first_angles.map(i=>'<div class="entry"><button class="plain" data-twin="'+i+'">'+i+'°</button><span class="mono">'+amplitudeText(t.disk[i])+'</span></div>').join("")+
    '<p class="minor">Select an angle to revisit it. Each number has a real and an imaginary part. The gap is the distance between the two complex predictions.</p></div></div>',"Scattering · Certified four-angle example");
  draw=fifthDraw;
  const pick=i=>{fifth.angle=i;fifth.record=null;twins()};
  $("twinBest").onclick=()=>pick(s.best);
  $("twinFine").onclick=()=>pick(10809/32);
  for(const b of document.querySelectorAll("[data-twin]"))b.onclick=()=>pick(Number(b.dataset.twin));
  $("twinError").onchange=e=>{fifth.error=Number(e.target.value);pick(fifth.angle)};
  $("twinRange").onchange=e=>{pick(Number(e.target.value));$("twinRange").focus?.()};
  $("twinRange").oninput=e=>{
    const i=Number(e.target.value);fifth.angle=i;fifth.record=null;
    $("twinValue").textContent="Receiver angle · "+i+"°";
    $("twinDisk").textContent=amplitudeText(t.disk[i]);$("twinRival").textContent=amplitudeText(t.rival[i]);
    $("twinGap").textContent=fmt(fifthState().d,7);
    $("twinPrompt").innerHTML="<h2>Moving the receiver</h2><p>Look for the highest gap above the dashed line.</p>";
    if($("twinLast"))$("twinLast").hidden=true;
    fifthDraw();
  };
  $("twinRead").onclick=()=>{
    if(fifth.record){fifth.hidden=fifth.hidden==="rival"?"disk":"rival";pick(112);return}
    const state=fifthState();
    const reply=state.overlap?state.disk.map((v,j)=>(v+state.rival[j])/2):state[fifth.hidden].slice();
    const fits=["disk","rival"].filter(k=>Math.hypot(...state[k].map((v,j)=>v-reply[j]))<=fifth.error+t.display_radius);
    fifth.record={reply,id:fits[0],separates:fits.length===1};twins();
  };
  draw();
}

// This controller reconstructs its state from raw powers only. In the replay,
// compare the proposed experiment to the one actually simulated before reading it.
const splitTrial={sample:"A",adaptive:true,shots:0};
const splitLabels=["C1","S1","C2","C3","C1+S1","C1+C2","S1+C2","C1+C3","S1+C3"];
function splitReplay(readings,adaptive){
  const {X,U,scan,max_width,normalized_radius:e,fixed_upper}=DATA.feedback.plan;
  const s={n:readings.length,adaptive,arc:null,cell:0,reverse:false,verdict:null,scaled:[],phases:[]};
  if(readings.length<9)return {...s,drive:splitLabels[readings.length],phase:null};
  const [a,b,c,d,ab,ac,bc,ad,bd]=readings;
  const cross=(v,x,y)=>v-(x+y)/2;
  const gap=Math.hypot(a-b,2*cross(ab,a,b));
  const tests=[gap>3*U, Math.abs((a+b)/2-4*X)+gap/2>7.5*U,
    Math.hypot(cross(ac,a,c),cross(bc,b,c))>1.5*U, c>.025*X,
    Math.hypot(cross(ad,a,d),cross(bd,b,d))>1.5*U, c>5.2*U];
  const gate=tests.indexOf(true);
  if(gate!==-1)return {...s,verdict:[0,4].includes(gate)?"pair":"single"};
  for(let i=9;i<=readings.length;i++){
    let phase,drive;
    if(!adaptive){phase=2*Math.PI*(i-9)/(fixed_upper-9);drive="fixed"}
    else if(i<11){phase=Math.PI/2*(i-9);drive="locate"}
    else{
      const [lo,hi]=s.arc;
      if(hi-lo>max_width){phase=(lo+hi+Math.PI)/2;drive="narrow"}
      else{
        phase=lo+(s.cell+.5)*(hi-lo)/scan+(s.reverse?Math.PI:0);
        drive=s.reverse?"reverse":"scan";
      }
    }
    phase=(phase+2*Math.PI)%(2*Math.PI);
    if(i===readings.length)return {...s,drive,phase};
    const y=(readings[i]-3*X)/U;
    s.scaled.push(y);s.phases.push(phase);
    if(!adaptive){
      if(i===fixed_upper-1)s.verdict=Math.max(...s.scaled)-Math.min(...s.scaled)>2*e?"pair":"single";
    }else if(i===10){
      const mid=Math.atan2(y,s.scaled[0]),half=Math.asin(Math.SQRT2*e);
      if(Math.hypot(...s.scaled)<1-Math.SQRT2*e)s.verdict="single";
      else s.arc=[mid-half,mid+half];
    }else if(drive==="narrow"){
      const mid=(s.arc[0]+s.arc[1])/2, limit=Math.sin((s.arc[1]-s.arc[0])/2);
      s.arc=[mid-Math.asin(Math.min(limit,Math.max(0,e-y))),
             mid+Math.asin(Math.min(limit,Math.max(0,e+y)))];
    }else if(drive==="scan"||drive==="reverse"){
      if(!s.reverse&&y>e)s.reverse=true;
      else if(s.reverse&&y< -e)s.verdict="pair";
      else if(++s.cell===scan)s.verdict="single";
    }
    if(s.verdict){
      if(i+1!==readings.length)throw Error("Extra readings after decision");
      return {...s,drive:null,phase:null};
    }
  }
}
function splitDraw(s,drive){
  const [c,w,h]=area("splitMap"),{scan}=DATA.feedback.plan, TAU=2*Math.PI;
  const X=w/2,Y=h*.39,R=Math.min(w*.355,h*.27),small=w<400;
  const pt=(a,r=R)=>[X+r*Math.cos(a),Y-r*Math.sin(a)];
  function arc(a,b,r,color,width){
    c.beginPath();c.arc(X,Y,r,-b,-a);
    c.lineWidth=width;c.strokeStyle=color;c.stroke();
  }
  const muted="#90a9a9", dark="#385052";
  for(let j=0;j<24;j++){
    let a=TAU*j/24;
    line(c,...pt(a,R+9),...pt(a,R+(j%6?13:19)),j%6?dark:muted,1);
    if(!(j%6))label(c,(15*j)+"°",...pt(a,R+31),muted,"center",11);
  }
  disk(c,X,Y,R,"#152d30",dark,6);
  if(s.adaptive&&!s.verdict){
    const [lo,hi]=s.arc||[0,TAU], step=(hi-lo)/scan;
    const begin=lo+s.cell*step;
    arc(begin,hi,R,cool,6);
    if(s.arc&&hi-lo<=DATA.feedback.plan.max_width){
      for(let j=0;j<scan;j++)disk(c,...pt(lo+(j+.5)*step,R+11),2.2,j<s.cell?dark:light);
    }
  }
  for(const a of s.phases)disk(c,...pt(a,R-10),2.4,muted);
  if(s.phase!=null){
    line(c,...pt(s.phase,R*.6),...pt(s.phase,R+7),hot,1.6);
    disk(c,...pt(s.phase),5.2,hot,"#132326",1);
    if(s.reverse)disk(c,...pt(s.phase+Math.PI),5.2,null,hot,1.5);
  }
  const residual=s.arc?(s.arc[1]-s.arc[0])*(1-s.cell/scan):TAU;
  const code=s.verdict?(s.verdict==="pair"?"Two disks":"One disk"):
    s.adaptive?fmt(residual/rad,1)+"°":String(s.phases.length)+" / 51";
  label(c,code,X,Y-7,s.verdict?light:cool,"center",small?16:20);
  label(c,s.verdict?"decision":s.adaptive?"arc left":"grid tested",X,Y+14,light,"center",11);
  const left=16,right=w-left,base=h*.877,amp=h*.064;
  label(c,(s.verdict?"Last":"Next")+" current",left,h*.754,light,"left",12);
  label(c,drive.phase==null?drive.drive:fmt(drive.phase/rad,2)+"°",right,h*.754,hot,"right",12);
  line(c,left,base,right,base,dark,1);
  c.beginPath();
  for(let j=0;j<=320;j++){
    const t=TAU*j/320, y=drive.coefficients.reduce((u,[a,b],i)=>u+a*Math.cos((i+1)*t)+b*Math.sin((i+1)*t),0);
    const x=left+(right-left)*j/320;
    if(j===0)c.moveTo(x,base-amp*y);else c.lineTo(x,base-amp*y);
  }
  c.strokeStyle=hot;c.lineWidth=2;c.stroke();
  label(c,"0°",left,h-10,muted,"left",11);label(c,"360°",right,h-10,muted,"right",11);
}

function split(){
  const trial=splitTrial, P=DATA.feedback.plan, controls=trial.adaptive?"feedback":"fixed";
  const trace=DATA.feedback.traces[trial.sample+"-"+controls];
  const n=trial.shots, rows=trace.slice(0,n), s=splitReplay(rows.map(r=>r.raw_reply),trial.adaptive);
  const end=Boolean(s.verdict),budget=trial.adaptive?P.adaptive_upper:P.fixed_upper;
  const drive=trace[end?n-1:n], last=rows.at(-1);
  if(!end&&(s.drive!==drive.drive||Math.abs(s.phase-drive.phase)>1e-9))
    throw Error("Replay diverged from the simulated experiment");
  const h=end?(s.verdict==="pair"?"Two disks":"One disk"):
    n<9?"Start with nine power readings":!trial.adaptive?"Test the entire phase grid":
    s.drive==="locate"?"Locate the possible directions":s.drive==="narrow"?"Tighten the arc":
    s.reverse?"Test the opposite phase":"Sweep the remaining arc";
  const detail=end?(s.verdict==="pair"?
    (s.reverse?"A positive answer followed by a low opposite answer rules out every single disk.":"The readings vary too much for a single disk."):
    (s.reverse?"Every cell of the remaining arc has failed the pair test.":"The fixed scan varies too little for a pair.")):
    n<9?"Measure four pure harmonics and five mixtures. These screen out large differences in location, strength and spacing.":
    !trial.adaptive?"The same 51 phases follow the opening in every trial. Compare the largest and smallest normalized readings at the end.":
    s.drive==="locate"?"A pair projects onto two perpendicular directions. These readings locate a whole arc that could still contain its doubled angle.":
    s.drive==="narrow"?"The next phase is perpendicular to the center of the arc. Its reading cuts down the possible range even when spacing is unknown.":
    s.reverse?"The earlier high reading forces any surviving single to have positive offset. A sufficiently negative reply now rules out every single disk.":
    "A low reply excludes this cell. A high reply forces a sign for every surviving single, so we can retry on the opposite side.";
  const sample=select("splitCase","Hidden sample",["A","B"].map(x=>opt(x,"Sample "+x,x===trial.sample)));
  const strategy=select("splitPlan","Current selection",[opt("feedback","Feedback",trial.adaptive),opt("fixed","Fixed list",!trial.adaptive)]);
  const stage=n<9?9:n<13&&trial.adaptive?13:n<24&&trial.adaptive?24:trace.length;
  const next=end?"Complete":drive.phase==null?drive.drive:fmt(s.phase/rad,3)+"°";
  const scaled=s.scaled.at(-1);
  const fact=trial.adaptive?"12 – 28":"48 – 60";
  const message=end?'<p class="gap"><strong>Hidden sample '+trial.sample+'</strong> · '+
    (trial.sample==="A"?"Two equal disks, 5° axis, center spacing 0.000362.":"One centered disk, squared radius 2.00000002 × 10⁻¹⁴.")+
    ' The other strategy took '+DATA.feedback.traces[trial.sample+"-"+(trial.adaptive?"fixed":"feedback")].length+' readings.</p>':"";
  render(title("One disk or two?","Choose whether the last answer shapes the next current. Each replay uses the same hidden conductor and noise rule for both strategies.",sample+strategy)+
    '<div class="layout"><section class="board"><div class="board-head"><h3>Doubled axis angle</h3><span class="minor">Boundary power · Simulation</span></div>'+
    '<div class="figure">'+canvas("splitMap","Ring of doubled angles, previous phases and the next applied current as a function of boundary angle")+'</div>'+
    '<div class="legend">'+(trial.adaptive?key(cool,"Arc still to test",true):"")+key("#90a9a9","Phases used")+key(hot,"Current pattern",true)+'</div></section>'+
    '<section class="sheet">'+grid([["Readings",n],["Budget",budget],["Optimum",'<span class="splitBound">'+fact+'</span>']])+
    '<div class="prompt" aria-live="polite"><h2>'+h+'</h2><p>'+detail+'</p>'+message+'</div>'+
    '<div class="splitValues"><div class="entry">Next drive<span class="mono">'+next+'</span></div>'+
    '<div class="entry">Last power loss<span class="mono">'+(last?last.raw_reply.toExponential(10):"—")+'</span></div>'+
    '<div class="entry">Scaled reply<span class="mono">'+(scaled===undefined?"—":fmt(scaled,7))+'</span></div>'+
    '<div class="entry">Decision levels<span class="mono">± '+fmt(P.normalized_radius,7)+'</span></div></div>'+
    '<div class="actions">'+btn("splitBack","Back")+btn("splitJump",end?"Compare":stage<trace.length?"To shot "+stage:"Finish")+btn("splitTake",end?"Restart":"Read power",true)+'</div></section></div>'+
    '<div class="details split"><div class="stacked"><h2>What a reading can rule out</h2><p>One disk gives an almost constant reply to the mixed currents. Two disks trace a cosine as the phase changes. Rotating a pair through 180° leaves it unchanged, so the instrument doubles its axis angle to cover one circle.</p>'+
    '<p>After shot nine, subtract 3X from raw power and divide by U. Here X is 5 × 10⁻¹⁵ and U is about 1.13975 × 10⁻²¹. The scan compares scaled replies with the displayed levels. The fixed plan compares their range to twice that level.</p></div>'+
    '<div class="stacked"><h2>What the budgets mean</h2><p>For every allowed sample and error sequence, 28 feedback readings suffice. No fixed design can guarantee the same decision in 47. The intervals above bracket the smallest worst-case budgets. They include the nine opening readings.</p>'+
    '<p>The pair is centered in a unit tank. Its members have radius 10⁻⁷ and conductivity 3. One circular rival may have any interior position, size and positive contrast. This ideal experiment assumes full boundary access and a power error limit of approximately 5.69307 × 10⁻²². No laboratory precision is implied.</p></div></div>',
    "Synthetic replay · Nonlinear conductivity model · First three harmonics");
  draw=()=>splitDraw(s,drive);
  const change=(shots,id)=>{trial.shots=shots;split();$(id)?.focus?.({preventScroll:true})};
  $("splitBack").disabled=n===0;
  $("splitBack").onclick=()=>change(Math.max(0,n-1),"splitBack");
  $("splitCase").onchange=e=>{trial.sample=e.target.value;change(0,"splitCase")};
  $("splitPlan").onchange=e=>{trial.adaptive=e.target.value==="feedback";change(0,"splitPlan")};
  $("splitJump").onclick=()=>{if(end)trial.adaptive=!trial.adaptive;change(end?0:stage,"splitJump")};
  $("splitTake").onclick=()=>change(end?0:n+1,"splitTake");
  draw();
}


const bandView={mode:"adaptive",idx:43,hidden:0,done:false};
const bandTiles=[];
function bandSlice(which){
  if(bandTiles[which])return bandTiles[which];
  const n=230,layer=document.createElement("canvas");
  layer.height=layer.width=n;
  const g=layer.getContext("2d");
  const {order,terms}=DATA.bands.materials[which];
  for(let r=0;r<n;r++)for(let j=0;j<n;j++){
    const x=(2*j+1)/n-1,y=1-(2*r+1)/n,t=Math.hypot(x,y);
    if(t>1)continue;
    const val=terms.reduce((a,[k,w])=>a+w*t**k,0)*Math.cos(order*Math.atan2(y,x));
    const m=Math.min(1,Math.asinh(2*Math.abs(val))/Math.asinh(70));
    const target=val>0?[0,122,103]:[191,67,8];
    g.fillStyle="rgb("+[235,242,239].map((a,i)=>Math.round(a+(target[i]-a)*m)).join(",")+")";
    g.fillRect(j,r,1,1);
  }
  bandTiles[which]=layer;
  return layer;
}
function bandRecord(){
  const B=DATA.bands, S=bandView, direct=S.mode==="known";
  const run=direct?B.fixed:B[S.mode], index=direct?run.readings.length-1:S.idx;
  const [lo,hi,common]=run.readings[index];
  const ticks=BigInt(Math.abs(lo-hi)), threshold=2n*999000000000n**2n;
  const separates=ticks>2n&&(ticks-2n)**2n>threshold;
  const shared=(ticks+2n)**2n<=threshold;
  if((common===null&&!separates)||(common!==null&&!shared))throw Error("Unresolved interval check");
  if(shared){
    for(const pred of [lo,hi]){
      if(2n*(BigInt(Math.abs(common-pred))+1n)**2n>999000000000n**2n)
        throw Error("Illegal common reply");
    }
  }
  const step=direct?1:index+1;
  const read=step-1+Number(S.done);
  const reply=separates?run.final_replies[S.hidden]:common;
  const e=.999/Math.SQRT2;
  if(separates&&2n*(BigInt(Math.abs(reply-[lo,hi][S.hidden]))+1n)**2n>999000000000n**2n)
    throw Error("Illegal final reply");
  const weights=S.mode==="adaptive"?B.weights[index]:(()=>{
    const j=Math.floor(index/58),col=index%58;
    const u=2*Math.PI*(.25+(2*col+j%2-115)/116);
    const v=2*Math.PI*(.25+(j-33)/68);
    return [1,Math.cos(u)/Math.SQRT2,Math.sin(u)/Math.SQRT2,-Math.cos(v)/Math.SQRT2,-Math.sin(v)/Math.SQRT2]
  })();
  return {read,step,budget:direct?1:run.readings.length,pred:[lo/1e12,hi/1e12],
    e,reply:reply/1e12,separates,direct,weights,mode:S.mode};
}
function drawBands(){
  const d=bandRecord(), [c,w,h]=area("bandBoard"), small=w<395;
  const r=Math.min(w*.205,h*.208),y=h*.251;
  for(let i=0;i<2;i++){
    const x=w*(.25+i*.5);
    disk(c,x,y,r,"#1b3438","#57767a",1);
    const sz=r*.75;
    c.drawImage(bandSlice(i),x-sz,y-sz,2*sz,2*sz);
    disk(c,x,y,sz,null,"#d5e1df",.8);
    // Current scale is common to both candidates. Orange enters, green leaves.
    for(let j=0;j<160;j++){
      const t=Math.PI*j/80,m=d.weights.reduce((a,v,k)=>a+v*Math.cos((k+1)*t),0);
      c.beginPath();c.arc(x,y,r+3,t-.018,t+.018);
      c.strokeStyle=m>=0?hot:cool;c.lineWidth=1+2*Math.abs(m);c.stroke();
    }
    label(c,["A   Order 2","B   Order 4"][i],x,y+r+23,light,"center",small?11:13);
  }
  const a=small?31:47,b=w-(small?12:20);
  const range=d.pred.map(v=>[v-d.e,v+d.e]);
  const g=Math.abs(d.pred[0]-d.pred[1])-2*d.e;
  const close=Math.abs(g)<.035&&!(bandView.done&&d.separates);
  const center=close?(d.pred[0]+d.pred[1])/2:0;
  const m=close?Math.max(.002,Math.abs(g)*1.24):Math.max(1.5,Math.abs(d.pred[0])+d.e+.05,Math.abs(d.pred[1])+d.e+.05);
  const X=v=>a+(b-a)*(.5+(v-center)/(2*m));
  const inside=v=>Math.abs(v-center)<m;
  const clipped=v=>Math.max(a,Math.min(b,X(v)));
  const y0=h*.676,y1=h*.786;
  label(c,close?"Power near the decision · zoom":"Allowed power readings",a,h*.582,light,"left",small?11:13);
  if(inside(0))line(c,X(0),y0-15,X(0),y1+18,"#54696b",1);
  for(const [i,[lo,hi]] of range.entries()){
    const c0=[cool,hot][i],yy=i?y1:y0;
    label(c,i?"B":"A",a-14,yy,c0,"right",13);
    line(c,clipped(lo),yy,clipped(hi),yy,c0,3);
    for(const end of [lo,hi])if(inside(end))line(c,X(end),yy-7,X(end),yy+7,c0,2);
    if(inside(d.pred[i]))disk(c,X(d.pred[i]),yy,5.2,c0,"#102426",1.7);
  }
  if(bandView.done){
    const x=X(d.reply);
    line(c,x,y0-15,x,y1+16,"#f9ffff",1.5);
    disk(c,x,(y0+y1)/2,3.2,"#f9ffff");
  }
  for(const t of [-1,0,1]){
    const value=close?center+t*m*.7:t;
    label(c,close?fmt(value,5):String(value),X(value),h*.875,"#a5bdc0","center",11);
  }
  const gap=Math.abs(d.pred[0]-d.pred[1])-2*d.e;
  label(c,(d.separates?"Gap   ":"Overlap   ")+fmt(Math.abs(gap),7),w/2,h*.955,d.separates?hot:cool,"center",13);
}

function bandLab(){
  const d=bandRecord(), s=bandView;
  const last=d.step===d.budget, final=last&&s.done;
  const headline=final?(s.hidden===0?"Only the lower band fits":"Only the higher band fits"):
    d.separates?"The next reading can settle it":s.done?"Both patterns still fit":"One reply can fit both patterns";
  const hint=final?"This answer is legal for "+(s.hidden===0?"A":"B")+" and outside the other interval. Switch endings to check the same entire prefix with the other answer.":
    d.direct?"Given just the two pictured candidates, go directly to the current that separates them. The larger budgets allow a continuum of other patterns.":
    d.separates?"The two allowed intervals are disjoint. Every earlier reply in this run was compatible with both conductors. Take the last reading or return to any earlier shot.":
    "The two intervals overlap, even after accounting for the numerical error. A common answer leaves both conductors possible."+
    (s.mode==="adaptive"?" Feedback can still eliminate other patterns.":" The current grid is fixed before the first reading.");
  const controls=select("bandPlan","What is known",[
    opt("adaptive","Two bands · feedback",s.mode==="adaptive"),
    opt("fixed","Two bands · fixed list",s.mode==="fixed"),
    opt("known","Just these two patterns",s.mode==="known")]);
  const slider=d.direct?"":'<label class="stack"><span>Inspect shot '+d.step+' of '+d.budget+'</span><input type="range" min="1" max="'+d.budget+'" value="'+d.step+'" id="bandRange" aria-label="Shot number"></label>';
  const skip=d.direct?"":btn("bandStart",last?"Start over":"Last shot");
  const primary=final?"Switch ending":s.done?"Next current":"Take reading";
  render(title("How long can two conductors agree?","Two different interiors share a sequence of readings. Change the current strategy, then test the last reply.",controls)+
    '<div class="layout"><section class="board"><div class="board-head"><h3>Two possible interiors</h3><span class="minor">Power in units of Γ</span></div>'+
    '<div class="figure">'+canvas("bandBoard","Two conductivity patterns on the same disk, applied currents around the tank and permitted scalar readings with a magnified view near separation")+'</div>'+
    '<div class="legend">'+key(cool,"A interval",true)+key(hot,"B interval",true)+(s.done?key("#f9ffff","Reply"):"")+'</div></section>'+
    '<section class="sheet">'+grid([["Readings",d.read],["Pair left",final?1:2],["Plan length",d.budget]])+
    '<div class="prompt" aria-live="polite"><h2>'+headline+'</h2><p>'+hint+'</p></div>'+
    '<div><div class="entry">Prediction A<span class="mono">'+fmt(d.pred[0],8)+'</span></div>'+
    '<div class="entry">Prediction B<span class="mono">'+fmt(d.pred[1],8)+'</span></div>'+
    '<div class="entry">Allowed error<span class="mono">± '+fmt(d.e,8)+'</span></div>'+
    (s.done?'<div class="entry"><b>Reading</b><span class="mono">'+fmt(d.reply,8)+'</span></div>':'')+'</div>'+
    slider+'<div class="actions">'+skip+btn("bandTake",primary,true)+'</div></section></div>'+
    '<div class="details split"><div class="stacked"><h2>45 readings or at least 1,830?</h2><p>The task is to tell which band of variation the interior contains. Any mixture of the first two angular modes is allowed in one band, and any mixture of the third and fourth in the other, with unit coefficient norm and known radial profiles. The two pictured cases use just order 2 and order 4.</p>'+
    '<p>Every fixed design needs at least 1,830 readings under these assumptions. The displayed grid uses 1,972. With feedback, 45 suffice for the same problem. A single comparison can exclude a whole group of possibilities on one side.</p></div>'+
    '<div class="stacked"><h2>What the color shows</h2><p>Inside the disk, teal marks increases and orange decreases from conductivity 2. Both pictures amplify the tiny variations on the same nonlinear scale. Ring segments show opposite signs of the applied current. The two bars show permitted readings for the pictured pair.</p>'+
    '<p>These simulated powers come from the nonlinear transmission equation. Each reading is a loss from a known reference, in units of Γ ≈ 1.77979 × 10⁻¹². The lab replays exact integer records. This sensitivity has not been demonstrated with physical electrodes.</p></div></div>',
    "Nonlinear simulation · Two possible endings · Full boundary access");
  draw=drawBands;
  const reset=(idx,id)=>{s.idx=idx;s.done=false;s.hidden=0;bandLab();$(id)?.focus?.({preventScroll:true})};
  $("bandPlan").onchange=e=>{s.mode=e.target.value;reset(({fixed:1970,adaptive:43,known:0})[s.mode],"bandPlan")};
  if(!d.direct){
    $("bandStart").onclick=()=>reset(last?0:d.budget-1,"bandStart");
    $("bandRange").onchange=e=>reset(Number(e.target.value)-1,"bandRange");
  }
  $("bandTake").onclick=()=>{
    if(final)s.hidden=1-s.hidden;
    else if(s.done){s.idx++;s.done=false}
    else s.done=true;
    bandLab();$("bandTake")?.focus?.({preventScroll:true});
  };
  draw();
}


// One plane wave. All controller decisions below operate on integer ticks.
const aperture=DATA.receivers;
const wallGame={hidden:63,mode:"adaptive",source:"common",manual:null,hist:[]};
const waveNoise=3000000;
function boardAlive(s){
  return s.hist.length?s.hist[s.hist.length-1].after:Array.from({length:aperture.candidates},(_,i)=>i+1);
}
function nextSlot(s){
  const live=boardAlive(s);
  if(live.length<2)return null;
  if(s.mode==="fixed")return s.hist.length+1;
  return s.manual??live[Math.floor(live.length/2)-1];
}
function wallColor(j,index){
  return index<=j?cool:hot;
}
function asPair(v){
  return fmt(v[0]/aperture.unit,4)+(v[1]<0?" − ":" + ")+fmt(Math.abs(v[1])/aperture.unit,4)+"i";
}
function aim(j){
  return aperture.tests[j-1].slot*360/aperture.angles_per_turn;
}
function takeFromWall(s){
  const live=boardAlive(s), j=nextSlot(s);
  if(j===null)return;
  const t=aperture.tests[j-1];
  // Common replies are legal for every wall on their entire side of a split.
  // The alternate instrument uses independent CFIE readings. Add a deterministic
  // disturbance in eight directions, leaving 1000 ticks for rounding.
  let reply=t.common[Number(s.hidden>j)];
  if(s.source==="computed"){
    const z=t.observed[s.hidden-1];
    const d=[[5,0],[3,4],[0,5],[-3,4],[-5,0],[-3,-4],[0,-5],[3,-4]][(s.hist.length+3*j)%8];
    reply=z.map((v,i)=>v+d[i]*(waveNoise-1000)/5);
  }
  const allowance=BigInt(waveNoise+aperture.radius);
  const after=live.filter(i=>{
    const y=t.predictions[i-1], x=BigInt(y[0]-reply[0]), w=BigInt(y[1]-reply[1]);
    return x*x+w*w<=allowance*allowance;
  });
  if(!after.includes(s.hidden))throw Error("Measurement outside the discrete model");
  s.hist.push({j,reply,after});
  s.manual=null;
}
function panelFor(s){
  const live=boardAlive(s), done=live.length===1, j=nextSlot(s)??s.hist[s.hist.length-1].j;
  const t=aperture.tests[j-1], last=s.hist[s.hist.length-1];
  const ids=done?(s.hist.length>1?s.hist[s.hist.length-2].after:Array.from({length:64},(_,i)=>i+1)):live;
  const len=Math.hypot(...t.normal);
  const project=z=>(z[0]*t.normal[0]+z[1]*t.normal[1]-t.twice_threshold/2)/(aperture.unit*len);
  const allowance=(waveNoise+aperture.radius)/aperture.unit;
  const parts=[ids.filter(i=>i<=j),ids.filter(i=>i>j)].map(group=>{
    const y=group.map(i=>project(t.predictions[i-1]));
    return y.length?{n:y.length,lo:Math.min(...y)-allowance,hi:Math.max(...y)+allowance,peaks:y}:null;
  });
  return {live,done,j,t,last,ids,parts,project,allowance};
}
function drawWallSearch(){
  const [c,w,h]=area("searchView"), s=wallGame, {live,done,j,parts,last,project}=panelFor(s);
  const compact=w<450, ink2="#a9c1c3";
  const upper=h-(compact?131:142), R=Math.min(upper*.365,w*(compact ? .20 : .206));
  const ox=w*(compact ? .23 : .245),oy=upper*.51, a=aim(j)*rad;
  const left=w*.51, cols=8, dx=Math.min((w-left-1)/cols,(upper-38)/8);
  const start=left+(w-left-8*dx)/2, top=oy-4*dx;
  c.clearRect(0,0,w,h);
  label(c,done?"Recovered wall":"Receiver angle",ox,11,ink2,"center",compact?10:12);
  label(c,done?"Identified":"Possible walls",start+4*dx,11,ink2,"center",compact?10:12);
  // The incoming plane wave travels from left to right.
  for(let l=-6;l<=6;l++){
    const x=ox+l*.143*R;
    const dy=Math.sqrt(R*R-(x-ox)**2);
    line(c,x,oy-dy,x,oy+dy,"#274448",1);
  }
  disk(c,ox,oy,R,null,"#526d70",1);
  for(const t of aperture.tests){
    disk(c,ox+R*Math.cos(aim(t.split)*rad),oy-R*Math.sin(aim(t.split)*rad),1.6,"#728d8f");
  }
  for(const shot of s.hist){
    const b=aim(shot.j)*rad;
    disk(c,ox+R*Math.cos(b),oy-R*Math.sin(b),3.1,cool);
  }
  if(!done){
    line(c,ox,oy,ox+R*Math.cos(a),oy-R*Math.sin(a),light,1.6);
    disk(c,ox+R*Math.cos(a),oy-R*Math.sin(a),6,"#fff",accent,2);
  }
  disk(c,ox,oy,R*.53,"#152e33","#6c8c8f",1);
  if(done){
    const values=aperture.walls[live[0]-1];
    c.beginPath();
    values.forEach((z,i)=>{
      const r=R*.53*(1+30000*z/1e9),b=2*Math.PI*i/values.length;
      const x=ox+r*Math.cos(b),y=oy-r*Math.sin(b);
      if(i)c.lineTo(x,y);else c.moveTo(x,y);
    });
    c.closePath();c.strokeStyle=cool;c.lineWidth=1.05;c.stroke();
  }else{
    label(c,"?",ox,oy,light,"center",Math.max(19,R*.27));
  }
  label(c,done?"Relief ×30,000":fmt(aim(j),3)+"°",ox,oy+R+16,"#eef7f5","center",compact?10.5:13);
  const active=new Set(live);
  for(let index=1;index<=64;index++){
    const x=start+((index-1)%8+.5)*dx,y=top+(Math.floor((index-1)/8)+.5)*dx;
    const color=done?cool:wallColor(j,index);
    if(active.has(index)){
      c.fillStyle=color;c.fillRect(x-.434*dx,y-.423*dx,.868*dx,.846*dx);
      label(c,two(index),x,y+.65,"#102729","center",Math.max(8,Math.min(13,dx*.46)));
    }else{
      disk(c,x,y,Math.max(1.2,dx*.092),"#42595d");
    }
  }
  const x0=compact?16:27,x1=w-x0,y0=upper+56;
  line(c,0,upper+8,w,upper+8,"#365459");
  label(c,done?"Final measurement":"Predicted noisy readings",x0,upper+29,light,"left",compact?11:13);
  const limit=Math.max(.65,...parts.filter(Boolean).flatMap(o=>[Math.abs(o.lo),Math.abs(o.hi)]))+.05;
  const xp=x=>(x0+x1)/2+x*(x1-x0)/(2*limit);
  line(c,x0,y0+12,x1,y0+12,"#617b7d");
  line(c,xp(0),y0-10,xp(0),y0+36,"#8ea6a9",1);
  parts.forEach((o,index)=>{
    if(!o)return;
    const color=index===0?cool:hot;
    c.fillStyle=color;c.globalAlpha=.23;c.fillRect(xp(o.lo),y0,xp(o.hi)-xp(o.lo),24);c.globalAlpha=1;
    line(c,xp(o.lo),y0,xp(o.lo),y0+24,color,1.3);
    line(c,xp(o.hi),y0,xp(o.hi),y0+24,color,1.3);
    for(const p of o.peaks)line(c,xp(p),y0+6,xp(p),y0+18,color,2);
    label(c,(index===0?"A":"B")+" · "+o.n,(xp(o.lo)+xp(o.hi))/2,y0+41,color,"center",compact?10:12);
  });
  if(done){
    const x=xp(project(last.reply));
    line(c,x,y0-8,x,y0+29,"#ffffff",2);
    disk(c,x,y0+12,4,"#ffffff","#1f4142",1);
  }
  label(c,"0",xp(0),y0+41,ink2,"center",11);
  label(c,"Projection relative to the decision threshold",w/2,h-10,ink2,"center",compact?9:11);
}
function wallSearch(){
  const s=wallGame, {live,done,j,t,last,parts}=panelFor(s), adaptive=s.mode==="adaptive";
  const mode=select("searchMode","Receiver strategy",[
    opt("adaptive","Halve the field",adaptive),opt("fixed","Fixed order",!adaptive)]);
  const source=select("searchSource","Replies",[
    opt("common","Hardest shared reply",s.source==="common"),opt("computed","Separate simulation",s.source==="computed")]);
  const headline=done?"Wall "+two(live[0])+" identified":s.manual?"Preview a different angle":
    !adaptive?"Follow the fixed list":live.length===2?"One last decision":"Separate the survivors";
  const hint=done?"Every other candidate conflicts with at least one measurement. The teal outline magnifies radial departures from the unit circle by 30,000. All 64 shapes are strictly convex.":
    adaptive?"The next angle puts "+(parts[0]?.n??0)+" possible walls in A and "+(parts[1]?.n??0)+" in B. Even at the allowed error, no reply can fit both sides.":
      "Use the 63 angles in increasing order. A difficult wall can survive every comparison until the very last one.";
  const opts=aperture.tests.filter(u=>u.split>=live[0]&&u.split<live[live.length-1]);
  const manual=done||!adaptive?"":select("searchAngle","Choose the next receiver",[
      opt("auto","Median · "+fmt(aim(live[Math.floor(live.length/2)-1]),3)+"°",s.manual===null),
      ...opts.map(u=>opt(u.split,fmt(aim(u.split),3)+"° · after "+two(u.split),s.manual===u.split))]);
  const forecasts=parts.map((o,i)=>o?'<div class="entry"><span>Side '+(i?"B":"A")+' · '+o.n+' wall'+(o.n===1?"":"s")+'</span><span class="mono">'+fmt(o.lo,3)+' to '+fmt(o.hi,3)+'</span></div>':"").join("");
  const entries=s.hist.map((h,i)=>'<div class="entry"><span>'+two(i+1)+' · '+fmt(aim(h.j),3)+'°</span><span class="mono">'+asPair(h.reply)+'</span><b>'+h.after.length+' left</b></div>').join("");
  const extra=s.hist.length?'<details class="details"><summary>All readings · '+s.hist.length+'</summary>'+entries+'</details>':"";
  const chooser=live.length<2?"":'<details class="details"><summary>Complex predictions for the next receiver</summary><p class="minor">Centers after removing the disk response and multiplying by 600,000. Each solver disk has radius '+fmt(aperture.radius/aperture.unit,7)+'. The instrument can add a complex error of radius 0.30.</p>'+live.map(id=>'<div class="entry"><b>Wall '+two(id)+' · '+(id<=j?"A":"B")+'</b><span class="mono">'+asPair(t.predictions[id-1])+'</span></div>').join("")+'</details>';
  const take=done?btn("searchAgain","Try another wall",true):btn("searchTake","Take reading",true);
  const skip=done?"":btn("searchFinish","Finish run");
  const undo=s.hist.length?btn("searchUndo","Undo"):"";
  render(title("Find one wall among 64","A single plane wave hits a hidden obstacle. Predict how the surviving shapes will scatter it, then place the next receiver.",mode+source)+
    '<div class="layout"><section class="board"><div class="board-head"><h3>One illumination · k = 120</h3><span class="minor">Each area is π</span></div>'+
    '<div class="figure">'+canvas("searchView","Active receiver and surviving wall numbers, grouped by predicted noisy readings. The final view magnifies the recovered wall.")+'</div>'+
    '<div class="legend">'+key(cool,done?"Surviving wall":"A · up to "+two(j))+key(hot,done?"Last comparison B":"B · above "+two(j))+key("#728d8f","Possible receivers")+'</div></section>'+
    '<section class="sheet">'+grid([["Readings",s.hist.length],["Walls left",live.length],[done?"Last angle":"Next angle",'<span class="searchDeg">'+fmt(aim(j),2)+'°</span>']])+
    '<div class="prompt" aria-live="polite"><h2>'+headline+'</h2><p>'+hint+'</p></div>'+manual+
    '<div><h3>'+(done?"Last":"Predicted")+' ranges along the decision axis</h3>'+forecasts+
    (last?'<div class="entry"><b>Last reply · '+fmt(aim(last.j),3)+'°</b><span class="mono">'+asPair(last.reply)+'</span></div>':'')+
    '</div><div class="actions">'+undo+skip+take+'</div><div class="row">'+btn("searchReset","Reset this wall")+btn("searchHard","Worst fixed case")+'</div></section></div>'+
    extra+chooser+'<div class="details split"><div class="stacked"><h2>Why six readings beat 63</h2><p>Each angle separates two groups of numbered walls. The median cuts the largest remaining group in half. Six answers can isolate any of the 64 shapes. Fixing the angles in advance requires a way to separate every neighboring pair.</p>'+
    '<p>The proof checks the full circle between angles as well. Every receiver admits two shared replies, one for each side of some split. A fixed list of 62 leaves a neighboring pair that can share every reply. A tree of five decisions can distinguish at most 32 walls.</p></div>'+
    '<div class="stacked"><h2>What the instrument measures</h2><p>One reading is a complex far-field value. The lab subtracts the unit disk response and multiplies by 600,000. The error radius is 0.30 in these units. Lines in each band mark predictions projected on the direction separating the groups.</p>'+
    '<p>Shared replies deliberately keep an entire side possible. The other mode uses a separate boundary integral solver with added noise. Both compare the full complex numbers. Identification is restricted to this library of 64 simulated walls.</p></div></div>',
    "One incident wave · 63 selectable directions · Bounded complex error");
  draw=drawWallSearch;
  const redraw=id=>{wallSearch();$(id)?.focus?.({preventScroll:true})};
  const reset=id=>{s.hist=[];s.manual=null;redraw(id)};
  $("searchMode").onchange=e=>{s.mode=e.target.value;reset("searchMode")};
  $("searchSource").onchange=e=>{s.source=e.target.value;reset("searchSource")};
  if(manual)$("searchAngle").onchange=e=>{s.manual=e.target.value==="auto"?null:Number(e.target.value);redraw("searchAngle")};
  $("searchHard").onclick=()=>{s.hidden=63;s.source="common";s.mode="fixed";reset("searchTake")};
  $("searchReset").onclick=()=>reset("searchReset");
  if(undo)$("searchUndo").onclick=()=>{s.hist.pop();s.manual=null;redraw("searchTake")};
  if(!done){
    $("searchTake").onclick=()=>{takeFromWall(s);redraw(boardAlive(s).length===1?"searchAgain":"searchTake")};
    $("searchFinish").onclick=()=>{for(let rep=0;rep<63&&boardAlive(s).length>1;rep++)takeFromWall(s);redraw("searchAgain")};
  }else $("searchAgain").onclick=()=>{s.hidden=1+(s.hidden+Math.floor(63*Math.random()))%64;reset("searchTake")};
  draw();
}

const pages={scattering,receivers:wallSearch,twins,bands:bandLab,split,passage,crossed,tank,resolution,reconstruct,waves,data:water,heat,design,bead,strip,walls};
function route(){
  const name=Object.hasOwn(pages,location.hash.slice(1))?location.hash.slice(1):"scattering";
  for(const a of document.querySelectorAll("nav a")){
    const current=a.hash==="#"+name;
    a.classList.toggle("active",current);
    if(current)a.setAttribute("aria-current","page");else a.removeAttribute("aria-current");
  }
  pages[name]();window.scrollTo(0,0);
}
$("about").onclick=()=>{
  $("copy").innerHTML="<h2>How the instrument decides</h2><p>Six readings uses 64 equal-area simulated obstacles. Each complex measurement rules out walls inconsistent with the error allowance. Fifth receiver uses a disk and the center of a certified parameter box. The four shared directions come from an exact existence proof. Other predictions use an explicit error allowance. Twin conductors shows two different internal profiles and replays common power readings checked by an exact transmission series. One disk or two replays simulated raw power losses and recomputes the protocol in this browser. One wave replays an ellipse fit. Pressure paths compares two stopping rules on the same measured signal. Two drives tests before and after readings with one active electrode pair at a time. The field image is computed from the known simulator. The estimator received only the 12 indicated complex amplitudes, the incidence, the frequency and an initial parameter guess.</p><p>In the tank library, each candidate predicts an interval of readings for each experiment. A measurement rules out exactly the candidates whose intervals miss it. The count is known within the library when all survivors have the same number of inclusions.</p><p>In Blind tank, the 25 candidates use a Fourier and electrode-panel solver. The hidden readings use an independent triangular mesh, with shifts in geometry, conductivity and contacts. The uncertainty allowance was calibrated on four other simulations. A larger noise setting widens the allowance on the same observations.</p><p>The ring shows a background field computed before any reading. It does not display the hidden material. Check the candidate comparison below the evidence log for a direct disagreement test.</p><p>Wave imaging searches a radial wall or traces an energy current. External probe compares a separate point-source solver against an angular expansion. Two wires replays 28 scalar readings and a passive matrix inversion. Tank shape inverts the selected raw voltages directly in this browser. Its ambiguity test uses a separate model with unknown contact and physical arc lengths.</p><p>Resolution uses rational error bounds for two specified physical models. Real data uses archived water-tank voltages. Heat flow compares a flux prediction bound with a separate ODE simulation. At the highest noise the lab returns the midpoint of the simulated range. Neither the translated disks nor the radial sound example answers the connected plane-wave conjecture.</p>";
  $("guide").showModal();
};
window.addEventListener("hashchange",route);
let frame=0;
window.addEventListener("resize",()=>{cancelAnimationFrame(frame);frame=requestAnimationFrame(()=>draw())});
route();
