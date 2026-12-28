const fs = require('node:fs');
const assert = require('node:assert/strict');
const vm = require('node:vm');
const html=fs.readFileSync('explore.html','utf8');
const sources = [...html.matchAll(/<script>([\s\S]*?)<\/script>/g)].map(x=>x[1]);
assert.equal(sources.length, 2);
const helper = sources[1].split('const byId')[0];
const c = vm.createContext({});
const {worst,base,plotData,atLayer,decisions}=vm.runInContext(sources[0]+helper+';({worst,base,plotData,atLayer,decisions})',c);
assert.equal(base.length,20);
assert.equal(Object.keys(decisions).length,9);
let cases=[];
for(const t of [.15,.17,.20,.25])for (const p of [0,.005,.01,.02]) {
  let r=worst(t,p);
  assert(r.ratio>0&&r.ratio<1&&r.q>=0&&r.q<=1);
  if (r.q>0)assert(Math.abs(atLayer(t,p,r.q)-r.ratio)<1e-12);
  for(let q of [1e-10,.2164,...base.map(x=>x[0]),t,1]) assert(atLayer(t,p,q)+1e-12>=r.ratio);
  cases.push([t,p,r.ratio,r.q,atLayer(t,p,.2164)])
}
for(let i=0;i<=200;i++){
  let p=i/10000;
  let rendered=plotData(330,.20,p);
  assert(!/NaN|Infinity/.test(rendered.lines));
  for(let t of [15,17,18.88,19,20,25]) {
    let val=worst(t/100,p)
    for(let j=1;j<=100;j++)assert(atLayer(t/100,p,j/100)+1e-12>=val.ratio)
  }
}
assert(html.includes(plotData(860,.20,.01).lines));
// Exercise the published handlers with a small model of their DOM inputs.
// No network, browser or rendering engine is needed.
function element() {
  const listeners = {};
  const attrs = {};
  const classes = new Set();
  return {
    listeners, attrs, classes, textContent: '', innerHTML: '',
    addEventListener(name, callback) { listeners[name] = callback; },
    setAttribute(k, v) { attrs[k] = v; },
    classList: {toggle(k, active) { if (active) classes.add(k); else classes.delete(k); }},
    getBoundingClientRect() { return {width: this.width, left: 10}; }
  };
}
const ids = Object.fromEntries([...html.matchAll(/ id="([^"]+)"/g)].map(m => [m[1], element()]));
const buttons = [...html.matchAll(/<button data-cut="(\d+)" data-prob="(\d+)"/g)]
  .map(([,cut,prob])=>({...element(), dataset:{cut,prob}}));
assert.equal(buttons.length,3);
for (const id of ['cut','prob']) {
  ids[id].value = html.split('id="'+id+'"')[1].match(/value="([\d.]+)"/)[1];
}
ids.figure.width=860;
const page = vm.createContext({
  window:element(),
  document: {getElementById: id=>ids[id], querySelectorAll: selector=>{
    assert.equal(selector,'button'); return buttons;
  }}
});
vm.runInContext(sources.join('\n'), page);
const active = i=>buttons.forEach((b,j)=>assert.equal(b.attrs['aria-pressed'],String(i===j)));
for (const id of ['ratio','message','sample','margin']) {
  assert(html.includes('>'+ids[id].textContent+'</p>'),id);
}
active(1);
assert.equal(ids.ratio.textContent,'90.03690%');
assert(!ids.ratio.classes.has('short'));
buttons[0].listeners.click();
active(0);
assert.equal(ids.ratio.textContent,'89.99923%');
assert(ids.ratio.classes.has('short'));
assert(ids.sample.textContent.includes('89.99923%'));
buttons[2].listeners.click();
active(2);
assert.equal(ids.ratio.textContent,'89.97263%');
ids.cut.value='18.74';
ids.cut.listeners.input();
active(2);
assert.equal(ids.ratio.textContent,'89.97263%');
assert.equal(ids.cut.attrs['aria-valuetext'],'18.74%');
ids.prob.value='1.25';
ids.prob.listeners.input();
active(-1);
assert.equal(ids.prob.attrs['aria-valuetext'],'1.25%');
for (const width of [240,280,350,419,420,600,860,888]) {
  ids.figure.width=width;
  page.window.listeners.resize();
  assert.equal(ids.figure.attrs.viewBox,'0 0 '+width+' 276');
  for (const [x,t] of [[0,15],[64+(width-88)*.5,20],[width,25]]) {
    ids.figure.listeners.click({clientX:x+10});
    assert.equal(Number(ids.cut.value),t);
    assert.equal(ids.ratio.textContent,(100*worst(t/100,.0125).ratio).toFixed(5)+'%');
    assert(!/NaN|Infinity/.test(ids.plot.innerHTML));
  }
}
buttons[1].listeners.click();
active(1);
assert.equal(ids.ratio.textContent,'90.03690%');
process.stdout.write(JSON.stringify({decisions,cases}));
