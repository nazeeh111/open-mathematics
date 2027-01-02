/* Offline test of the actual shipped JS. A minimal document fixture exercises
   page callbacks. The optional native 2D canvas runs and exports the diagrams.
   This test does not emulate CSS layout or invoke a browser. */
const assert = require("node:assert/strict");
const fs = require("node:fs");
const path = require("node:path");
const vm = require("node:vm");
const root = path.join(__dirname,"..");
const read = n=>fs.readFileSync(path.join(root,n),"utf8");
const html=read("demo/index.html");
const parts=[...html.matchAll(/<script>([\s\S]*?)<\/script>/g)].map(m=>m[1]);
assert.equal(parts.length,3);
assert.equal(parts[1],read("demo/decision.js"));assert.equal(parts[2],read("demo/wall.js")+"\n"+read("demo/lab.js"));
const {rank,admit,minimax}=require("../demo/decision.js");
const info=JSON.parse(parts[0].replace(/^const DATA=/,"").replace(/;$/,""));
const sim=info.sim;
const python=JSON.parse(read("benchmarks/cross_solver.json"));
const exact=JSON.parse(read("benchmarks/plans.json"));
for(const port of ["full","restricted"]){
 const tests=Object.keys(sim.tests[port]);
 const initial=minimax(sim.worlds,rank(sim.worlds,port,tests,sim));
 assert.equal(initial.cost,Number(exact[port].adaptive.cost));
 assert.equal(initial.label,exact[port].adaptive.tests[0]);
 for(const trial of exact[port].exact_policy_replays){
   let current=sim.worlds, trace=[];
   while(current.length){
     const rows=rank(current,port,tests,sim,trace);
     const opt=minimax(current,rows);
     if(!opt.label)break;
     const t=rows.find(r=>r.label===opt.label);
     trace.push(t.label);
     current=admit(current,t.intervals,sim.measured[trial.case][port][t.index]);
   }
   assert.deepEqual(trace,trial.trace);
   assert.deepEqual(current.map(x=>x.id).sort(),trial.survivors.sort());
 }
}
console.log("26 goal-specific episodes including rejection agree with Python");
let runs=0;
for(const port of ["full","restricted"]){
  const tests=Object.keys(sim.tests[port]);
  for(const trial of python.menus[port].cases){
    let selected=sim.worlds, used=[];
    while(new Set(selected.map(x=>x.disks.length)).size>1){
      const next=rank(selected,port,tests,sim,used)[0];
      const y=sim.measured[trial.id][port][next.index];
      selected=admit(selected,next.intervals,y);
      assert.ok(selected.length<=next.worst);
      used.push(next.label);
    }
    assert.deepEqual(used,trial.count_policy.history);
    assert.deepEqual(selected.map(x=>x.id).sort(),trial.count_policy.survivors.sort());
    runs++;
  }
}
console.log(runs,"independent JS replays agree with Python traces");
const native = process.env.RENDER_CHARTS ? require("@napi-rs/canvas") : null;
const noop=()=>{};
const fakeContext=()=>new Proxy({}, {get:(t,k)=>k in t?t[k]:noop});
let nodes={},buttons=[];
const sizes={searchView:[588,456],bandBoard:[588,456],splitMap:[588,456],fifthMap:[588,456],tankMap:[500,500],bands:[420,136],pulse:[400,128],shapes:[560,213],polar:[620,452],
             signal:[560,190],splits:[530,190],bench:[620,380],recon:[320,320],known:[320,320],realPlot:[400,190]};
function makeNode(id,tag="div"){
  const [w,h]=sizes[id]||[520,300];
  let v=tag==="canvas"&&native?native.createCanvas(w,h):{};
  if(!native||tag!=="canvas")v.getContext=fakeContext;
  Object.assign(v,{clientWidth:w,clientHeight:h,style:{},dataset:{},classList:{toggle:noop},
                   setAttribute:noop,removeAttribute:noop,showModal:noop});
  return v;
}
function collect(s){
  nodes={};buttons=[];
  for(const match of s.matchAll(/<(\w+)\b[^>]*>/g)){
    const tag=match[1],id=match[0].match(/ id="([^"]+)"/)?.[1];
    const elem=makeNode(id,tag);
    if(id)nodes[id]=elem;
    const attr=match[0].match(/ data-([a-z]+)="([^"]+)"/);
    if(attr){elem.dataset[attr[1]]=attr[2];buttons.push(elem)}
  }
}
const fixed={screen:makeNode("screen"),guide:makeNode("guide"),copy:makeNode("copy"),about:makeNode("about")};
Object.defineProperty(fixed.screen,"innerHTML",{set(s){this._text=s;collect(s)},get(){return this._text}});
const ctx={location:{hash:"#tank"}, window:{scrollTo:noop,addEventListener:noop,devicePixelRatio:1.5},
           document:{getElementById:id=>nodes[id]||fixed[id],
             createElement:tag=>makeNode("",tag),querySelectorAll(sel){
              const d = sel.match(/^\[data-(\w+)\]$/);
              return d?buttons.filter(v=>v.dataset[d[1]]!==undefined):[]}},
           Path2D:native?native.Path2D:class {moveTo(){}lineTo(){}},console};
vm.createContext(ctx);
for(let i=0;i<3;i++)vm.runInContext(parts[i],ctx,{filename:["data.js","decision.js","lab.js"][i]});
const run=code=>vm.runInContext(code,ctx);
function chart(id,name=id,bg="#132326"){
  if(!native)return;
  const el=nodes[id], c=native.createCanvas(el.width,el.height);
  const g=c.getContext("2d");g.fillStyle=bg;g.fillRect(0,0,c.width,c.height);g.drawImage(el,0,0);
  fs.mkdirSync(path.join(root,"work"),{recursive:true});
  fs.writeFileSync(path.join(root,"work",name+".png"),c.toBuffer("image/png"));
}
chart("tankMap","tank0");chart("bands","intervals","#f5f7f6");
nodes.advance.onclick();
assert.match(fixed.screen.innerHTML,/Two inclusions/);
if(nodes.fine){
 nodes.fine.onclick();
 assert.match(fixed.screen.innerHTML,/Take measurement/);
 nodes.advance.onclick();
}
nodes.strategy.onchange({target:{value:"greedy"}});
assert.equal(buttons.length,25);buttons[0].onclick();buttons[1].onclick();
assert.ok(nodes.duel.textContent.includes("intervals")||nodes.duel.textContent.includes("allowance"));
for(let i=1;i<=3;i++){
  assert.match(fixed.screen.innerHTML,/Take measurement/);
  nodes.advance.onclick();chart("tankMap","tank"+i);
}
assert.match(fixed.screen.innerHTML,/Two inclusions/);
nodes.advance.onclick();assert.match(fixed.screen.innerHTML,/Sample revealed/);
nodes.undo.onclick();nodes.restart.onclick();
nodes.sample.onchange({target:{value:12}});
nodes.advance.onclick();assert.match(fixed.screen.innerHTML,/No candidate fits/);
nodes.restart.onclick();nodes.sample.onchange({target:{value:4}});
nodes.noise.onchange({target:{value:250}});
assert.match(fixed.screen.innerHTML,/overlap/);
function page(s){ctx.location.hash="#"+s;run("route()")}
page("scattering");chart("echoField","echoStart");
assert.match(fixed.screen.innerHTML,/What can twelve readings/);
nodes.echoPhase.oninput({target:{value:120}});
nodes.echoStep.onclick();assert.match(fixed.screen.innerHTML,/The fit predicts/);
nodes.echoStep.onclick();assert.match(fixed.screen.innerHTML,/Held-out RMS/);
chart("echoField","echoEnd");chart("echoResponse","echoResponse","#f5f7f6");
for(let i=0;i<=2;i++){
 nodes.echoNoise.onchange({target:{value:i}});
 assert.match(fixed.screen.innerHTML,/The shape, revealed/);
}
nodes.echoReset.onclick();page("");assert.match(fixed.screen.innerHTML,/One wave, one shape/);
page("resolution");chart("splits","rates","#f5f7f6");
assert.match(nodes.outcome.innerHTML,/Separated/);
buttons[0].onclick();assert.match(nodes.outcome.innerHTML,/Overlap/);
nodes.err.oninput({target:{value:1}});assert.match(nodes.outcome.innerHTML,/Separated/);
page("reconstruct"); chart("flowMap","recovered");
nodes.flowReveal.onclick(); assert.match(nodes.flowReport.innerHTML,/Radial error/);
for(let j of [0,1,2,3]){
 nodes.precisionW.onchange({target:{value:j}});
 for(let i=0;i<=4;i++) nodes.flowDegree.oninput({target:{value:i}});
}
assert.match(nodes.flowReport.innerHTML,/unreliable/);
nodes.methodW.onchange({target:{value:"flux"}});nodes.flowStep.oninput({target:{value:60}});
chart("flowMap","flow");chart("flowPlot","flowSeries","#f5f7f6");
assert.match(nodes.flowReport.innerHTML,/Area error/);
nodes.body.onchange({target:{value:"calibration"}});nodes.flowReveal.onclick();
assert.match(nodes.flowReport.innerHTML,/crossed/);
page("bead"); chart("beadMap","bead0");
nodes.beadRead.onclick();
assert.match(fixed.screen.innerHTML,/Both disks still fit/);
nodes.beadBest.onclick();chart("beadMap","bead1");chart("beadCurve","beadCurve","#f5f7f6");
assert.match(fixed.screen.innerHTML,/243°/);
nodes.beadRead.onclick();assert.match(fixed.screen.innerHTML,/Disk B identified/);
nodes.beadNext.onclick();nodes.beadRead.onclick();assert.match(fixed.screen.innerHTML,/Disk A identified/);
nodes.beadE.onchange({target:{value:.04}});assert.match(fixed.screen.innerHTML,/Overlapping/);
nodes.beadAngle.onchange({target:{value:91}});nodes.beadToggle.onclick();assert.match(fixed.screen.innerHTML,/Unperturbed/);
page("strip");assert.match(fixed.screen.innerHTML,/Measure baseline/);
for(let j=0;j<12;j++)nodes.portAdvance.onclick();
chart("portMap","strip0");
for(let j=12;j<28;j++) nodes.portAdvance.onclick();
assert.match(fixed.screen.innerHTML,/Complete terminal response/);
nodes.portSite.onchange({target:{value:4}});chart("portMap","strip1");
nodes.portReset.onclick();nodes.portAll.onclick();assert.match(fixed.screen.innerHTML,/Complete terminal response/);
page("heat");chart("heatMap","heatStart");
assert.equal(run("rodPlan().idx"),15);
nodes.heatRead.onclick();chart("heatMap","heatNext");
assert.equal(run("rodPlan().alive.length"),7);
nodes.heatProbe.onchange({target:{value:2}});
nodes.heatRead.onclick();
assert.ok(run("rodPlan().alive.includes(13)"));
nodes.heatReset.onclick();
for(const profile of ["centered","skew"]){
  nodes.heatProfile.onchange({target:{value:profile}});
  for(const ratio of ["low","wide","shared"]){
    nodes.heatNoise.onchange({target:{value:ratio}});
    for(let j=1;j<=15;j++){
      run("heatTrial.slot="+j);
      nodes.heatReset.onclick();
      for(let i=0;i<4&&!run("rodPlan().done");i++){
        nodes.heatRead.onclick();
        assert.ok(run("rodPlan().alive.includes("+j+")"));
      }
      if(ratio==="shared"){
        assert.equal(run("rodPlan().alive.length"),15);
      }else{
        assert.equal(run("rodPlan().alive.length"),1);
        assert.ok(run("heatTrial.history.length")<=(profile==="centered"&&ratio==="low"?3:4));
        nodes.heatRead.onclick();
        assert.equal(run("heatTrial.history.length"),0);
      }
    }
  }
}
chart("heatMap","heatShared");
page("twins");
assert.equal(run("fifthState().best"),338);
chart("fifthMap","fiveBefore");
assert.equal(buttons.length,4);
for(let i=0;i<4;i++){
 buttons[i].onclick();
 assert.equal(run("fifthState().d"),0);
 nodes.twinRead.onclick();
 assert.match(fixed.screen.innerHTML,/Both walls still fit/);
}
nodes.twinRange.oninput({target:{value:337}});
assert.equal(nodes.twinValue.textContent,"Receiver angle · 337°");
nodes.twinRange.onchange({target:{value:337}});
assert.equal(run("fifth.angle"),337);
nodes.twinBest.onclick();
assert.equal(run("fifth.angle"),338);
assert.ok(run("fifthState().robust"));
chart("fifthMap","fiveBest");
nodes.twinRead.onclick();
assert.match(fixed.screen.innerHTML,/The second wall survives/);
chart("fifthMap","fiveRevealed");
nodes.twinRead.onclick();
nodes.twinError.onchange({target:{value:.026}});
nodes.twinBest.onclick();
nodes.twinRead.onclick();
assert.match(fixed.screen.innerHTML,/The disk survives/);
nodes.twinError.onchange({target:{value:.03}});
assert.equal(run("fifthState().overlap"),true);
nodes.twinRead.onclick();
assert.match(fixed.screen.innerHTML,/Both walls still fit/);
nodes.twinError.onchange({target:{value:.026945}});
nodes.twinBest.onclick();
assert.equal(run("fifthState().overlap"),true);
nodes.twinRead.onclick();
assert.match(fixed.screen.innerHTML,/Both walls still fit/);
nodes.twinFine.onclick();
assert.equal(run("fifth.angle"),337.78125);
assert.ok(run("fifthState().d")>.053890288 && run("fifthState().d")<.053890490);
assert.ok(run("fifthState().robust"));
chart("fifthMap","fiveFine");
nodes.twinRead.onclick();
assert.match(fixed.screen.innerHTML,/The disk survives/);
nodes.twinRead.onclick();
assert.equal(run("fifth.angle"),112);
for(const error of [.005,.02,.026,.026945,.03]){
 const safe=run("Array.from({length:360},(_,i)=>fifthState(i,"+error+")).map(s=>[s.d,s.robust,s.overlap])");
 for(const [i,[gap,robust,overlap]] of safe.entries()){
  const g=Math.hypot(info.twins.disk[i][0]-info.twins.rival[i][0],info.twins.disk[i][1]-info.twins.rival[i][1]);
  assert.ok(Math.abs(gap-g)<1e-10);
  assert.equal(robust,g>2*error+2e-7);
  assert.equal(overlap,g<=2*error-2e-7);
 }
}
page("walls");chart("wallMap","wall12");chart("wallSignal","wallSignal","#f5f7f6");
const checked=JSON.parse(read("benchmarks/shape.json"));
for(const [name,rec] of Object.entries(checked)){
 nodes.wallTrial.onchange({target:{value:name}});
 for(const [i,row] of rec.series.concat(rec.fem.at(-1)).entries()){
  nodes.wallCount.onchange({target:{value:i}});
  const got=run("recoverWall(DATA.shape['"+name+"'].readings["+i+"].voltages,"+(i===5?21:row.count/2-1)+")");
  assert.ok(Math.abs(got.area-row.area)<2e-7,"area "+name+" "+i+" "+got.area+" vs "+row.area);
  assert.equal(got.outline.length,256);
 }
}
nodes.wallReveal.onclick();assert.match(fixed.screen.innerHTML,/Difference from truth/);
chart("wallMap","wallMesh");
nodes.wallNext.onclick();nodes.wallMask.onclick();chart("maskMap","maskMap");
assert.match(fixed.screen.innerHTML,/Every first-step mask can fail/);
nodes.maskDouble.onclick();assert.match(fixed.screen.innerHTML,/Separated by one reading/);
nodes.rippleCount.onchange({target:{value:8}});chart("maskMap","mask8");
nodes.backWall.onclick();assert.match(fixed.screen.innerHTML,/Recover a wall/);
page("waves");chart("polar","wave");assert.match(nodes.finding.innerHTML,/Same reading/);
nodes.turnSide.onclick();assert.match(nodes.finding.innerHTML,/Signals separated/);
nodes.kind.onchange({target:{value:"radial"}});assert.match(nodes.finding.innerHTML,/Same reading/);
buttons.at(-1).onclick();assert.match(nodes.finding.innerHTML,/Signals separated/);
page("data");chart("recon");chart("known");chart("realPlot","realPlot","#f5f7f6");
for(let i=0;i<4;i++){
 nodes.phantom.onchange({target:{value:i}});
 for(const key of ["active","passive"])nodes.method.onchange({target:{value:key}});
}
page("design");chart("bench");
for(let t=0;t<3;t++)nodes.meter.onclick();
assert.match(fixed.screen.innerHTML,/Weak link found/);
nodes.precision.onchange({target:{value:.25}});nodes.meter.onclick();assert.match(fixed.screen.innerHTML,/A shared reply/);
fixed.about.onclick();
assert.match(fixed.copy.innerHTML,/instrument/);
page("passage");
nodes.frontReveal.onclick();chart("frontMap","frontOld");chart("frontCurve","frontGraph","#f5f7f6");
nodes.frontMethod.onclick();chart("frontMap","frontNew");
for(const id of ["01","02","03","pair"])for(const error of [0,1])for(const revised of [true,false]){
  nodes.frontCase.onchange({target:{value:id}});
  nodes.frontError.onchange({target:{value:error}});
  if(run("pathState.revision")!==revised)nodes.frontMethod.onclick();
  const observed=run("pathFigures(pathState)");
  const expected=run("DATA.fronts.cases[pathState.id].score[pathState.error][pathState.revision?'revised':'initial']");
  assert.ok(Math.abs(observed.score-expected.overlap)<1e-12);
  assert.ok(Math.abs(observed.fraction-expected.leaked_fraction)<1e-12);
}
chart("frontMap","frontPair");nodes.frontReset.onclick();
page("crossed");chart("crossMap","crossMap");chart("crossBars","crossBars","#f5f7f6");
assert.match(fixed.screen.innerHTML,/intervals overlap/);
nodes.crossFlip.onclick();assert.match(fixed.screen.innerHTML,/readings separate/);
nodes.crossScale.oninput({target:{value:0}});
nodes.crossType.onchange({target:{value:"constructed_on_this_mesh"}});
assert.match(fixed.screen.innerHTML,/intervals overlap/);
chart("crossMap","crossTensor");nodes.crossFlip.onclick();
assert.match(fixed.screen.innerHTML,/readings separate/);
nodes.crossType.onchange({target:{value:"different_fixed_contacts"}});
nodes.crossNoise.onchange({target:{value:4}});
assert.match(fixed.screen.innerHTML,/readings separate/);
nodes.crossFlip.onclick();assert.match(fixed.screen.innerHTML,/intervals overlap/);
page("split");
chart("splitMap","splitOpen");
const electricalCases=JSON.parse(read("benchmarks/feedback.json"));
for(const sample of ["A","B"])for(const plan of ["feedback","fixed"]){
  nodes.splitCase.onchange({target:{value:sample}});
  nodes.splitPlan.onchange({target:{value:plan}});
  const expected=electricalCases.traces[(sample==="A"?"pair":"single")+"-"+plan];
  const rows=info.feedback.traces[sample+"-"+plan];
  assert.equal(rows.length,expected.steps.length);
  for(let i=0;i<rows.length;i++){
    const step=expected.steps[i];
    assert.equal(rows[i].raw_reply,step.raw_reply);
    assert.deepEqual(rows[i].coefficients,step.coefficients);
    assert.doesNotMatch(fixed.screen.innerHTML,/Hidden sample [AB]<\/strong>/);
    const state=run("splitReplay(DATA.feedback.traces['"+sample+"-"+plan+"'].slice(0,"+i+").map(x=>x.raw_reply),"+(plan==="feedback")+")");
    assert.equal(state.verdict,null);
    assert.equal(state.drive,step.drive);
    assert.ok(Math.abs(state.phase-step.phase)<1e-10);
    if(state.arc){
      assert.ok(Math.abs(state.arc[0]-step.arc_before[0])<1e-12);
      assert.ok(Math.abs(state.arc[1]-step.arc_before[1])<1e-12);
    }
    if(sample==="A" && plan==="feedback" && [11,13,19,25].includes(i))chart("splitMap","split"+i);
    nodes.splitTake.onclick();
  }
  assert.match(fixed.screen.innerHTML,new RegExp("<h2>"+(sample==="A"?"Two disks":"One disk")+"</h2>"));
  assert.match(fixed.screen.innerHTML,/Hidden sample [AB]<\/strong>/);
  chart("splitMap","split"+sample+plan);
  nodes.splitBack.onclick();
  assert.equal(run("splitTrial.shots"),rows.length-1);
  nodes.splitTake.onclick();
  nodes.splitJump.onclick();
  assert.equal(run("splitTrial.shots"),0);
  assert.equal(run("splitTrial.adaptive"),plan==="fixed");
}
nodes.splitJump.onclick();
assert.equal(run("splitTrial.shots"),9);
nodes.splitJump.onclick();
assert.equal(run("splitTrial.shots"),13);
nodes.splitJump.onclick();
assert.equal(run("splitTrial.shots"),24);
nodes.splitJump.onclick();
assert.match(fixed.screen.innerHTML,/<h2>One disk<\/h2>/);
nodes.splitTake.onclick();
assert.equal(run("splitTrial.shots"),0);
console.log("Two blind electrical cases, both strategies, 172 issued drives and replies agree");

page("bands");
const proofBand=JSON.parse(read("benchmarks/bands.json"));
for(const plan of ["adaptive","fixed","known"]){
  nodes.bandPlan.onchange({target:{value:plan}});
  const transcript=proofBand[plan==="known"?"fixed":plan];
  if(plan!=="known"){
    assert.equal(run("bandRecord().step"),transcript.budget-1);
    assert.match(fixed.screen.innerHTML,/One reply can fit/);
    nodes.bandTake.onclick();
    assert.match(fixed.screen.innerHTML,/Both patterns still fit/);
    if(plan==="adaptive")chart("bandBoard","bandCommon");
    nodes.bandTake.onclick();
  }
  assert.match(fixed.screen.innerHTML,/The next reading can settle it/);
  assert.equal(run("bandRecord().separates"),true);
  if(plan==="adaptive")chart("bandBoard","bandSplit");
  nodes.bandTake.onclick();
  assert.match(fixed.screen.innerHTML,/Only the lower band fits/);
  if(plan==="fixed")chart("bandBoard","bandLower");
  nodes.bandTake.onclick();
  assert.match(fixed.screen.innerHTML,/Only the higher band fits/);
  if(plan==="known")continue;
  nodes.bandStart.onclick();
  assert.equal(run("bandRecord().step"),1);
  nodes.bandRange.onchange({target:{value:13}});
  assert.equal(run("bandRecord().step"),13);
  if(plan==="adaptive")chart("bandBoard","band13");
  nodes.bandStart.onclick();
  const checks=run("(()=>{const a=[];for(let j=0;j<bandRecord().budget;j++){bandView.idx=j;const z=bandRecord();a.push([z.pred[0],z.pred[1],z.reply,z.separates,z.weights.reduce((t,x)=>t+x*x,0)])}return a})()");
  for(let i=0;i<checks.length;i++){
    const [a,b,y]=transcript.readings[i],z=checks[i];
    assert.equal(z[0],a/1e12);assert.equal(z[1],b/1e12);
    assert.equal(z[2],(y??transcript.final_replies[0])/1e12);
    assert.equal(z[3],y===null);
    assert.ok(Math.abs(z[4]-2)<1e-10);
  }
}
console.log("Nonlinear witnesses, 2,017 precomputed power pairs and both last replies checked");

page("receivers");
const planSearch=JSON.parse(read("proofs/receiver-plan.json"));
const noiseless=JSON.parse(read("benchmarks/receiver_readings.json")).readings;
assert.equal(info.receivers.tests.length,63);
for(let j=0;j<63;j++){
  const row=info.receivers.tests[j], expected=planSearch.tests[j];
  const {observed,...record}=row;
  assert.deepEqual(record,expected);
  for(let i=0;i<64;i++)for(let a=0;a<2;a++){
    const z=observed[i][a]+row.reference[a];
    assert.ok(Math.abs(z-noiseless[i][j][a]*6e12)<=.51);
  }
}
assert.match(fixed.screen.innerHTML,/Separate the survivors/);
chart("searchView","search64");
nodes.searchTake.onclick();
assert.equal(run("boardAlive(wallGame).length"),32);
nodes.searchUndo.onclick();
assert.equal(run("nextSlot(wallGame)"),32);
nodes.searchAngle.onchange({target:{value:"7"}});
assert.equal(run("nextSlot(wallGame)"),7);
assert.match(fixed.screen.innerHTML,/Preview a different angle/);
nodes.searchTake.onclick();
assert.equal(run("boardAlive(wallGame).length"),57);
nodes.searchReset.onclick();
for(let i=1;i<=6;i++){
  nodes.searchTake.onclick();
  assert.equal(run("boardAlive(wallGame).length"),64>>i);
  if(i===3)chart("searchView","search8");
}
chart("searchView","search1");
assert.match(fixed.screen.innerHTML,/Wall 63 identified/);
nodes.searchHard.onclick();
assert.equal(run("nextSlot(wallGame)"),1);
nodes.searchFinish.onclick();
assert.equal(run("wallGame.hist.length"),63);
nodes.searchUndo.onclick();
assert.equal(run("String(boardAlive(wallGame))"),"63,64");
chart("searchView","search2");
nodes.searchTake.onclick();
nodes.searchAgain.onclick();
assert.notEqual(run("wallGame.hidden"),63);
nodes.searchMode.onchange({target:{value:"adaptive"}});
nodes.searchSource.onchange({target:{value:"computed"}});
assert.equal(run("wallGame.source"),"computed");
nodes.searchFinish.onclick();
assert.match(fixed.screen.innerHTML,/identified/);
for(const mode of ["adaptive","fixed"])for(const source of ["common","computed"]){
  const lengths=run("Array.from({length:64},(_,i)=>{const s={hidden:i+1,source:'"+source+"',mode:'"+mode+"',hist:[]};while(boardAlive(s).length>1&&s.hist.length<63)takeFromWall(s);return boardAlive(s).length===1&&boardAlive(s)[0]===s.hidden?s.hist.length:999})");
  assert.ok(Math.max(...lengths)<=(mode==="adaptive"?6:63));
  if(source==="common")assert.equal(Math.max(...lengths),mode==="adaptive"?6:63);
}
sizes.searchView=[288,358];
nodes.searchHard.onclick();
nodes.searchMode.onchange({target:{value:"adaptive"}});
chart("searchView","searchNarrow");
nodes.searchFinish.onclick();
chart("searchView","searchNarrowFinal");
sizes.searchView=[588,456];
console.log("All 64 walls, both schedules, simulated replies and full-side witnesses replayed");

console.log("All 17 views and primary interactions completed. Native drawing:",!!native);
