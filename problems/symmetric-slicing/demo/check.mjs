/** Exercise the script inside the downloaded file without network or dependencies.
 * A minimal document adapter tests handlers without emulating browser rendering.
 */
import {readFileSync} from 'node:fs';
import assert from 'node:assert/strict';
import {runInNewContext} from 'node:vm';
const file = x => readFileSync(new URL(x,import.meta.url),'utf8');
const html=file('two-points.html');
assert.ok(html.includes(file('acceptance.svg').trim()));
assert.ok(!html.match(/<(script|img)\b[^>]*\bsrc=/i));
const elements = new Map();
function element(){
  return {
    style:{},attributes:{},classList:{toggle(){}},appendChild(child){elements.set(child.id,child)},
    setAttribute(k,v){this.attributes[k]=v},getBoundingClientRect(){return {width:480,height:480,left:0,top:0}},
    setPointerCapture(i){this.capture=i},hasPointerCapture(i){return this.capture===i},focus(){}
  };
}
for (const [,id] of html.matchAll(/\bid="([^"]+)"/g)){
  assert.ok(!elements.has(id),id);
  elements.set(id,element());
}
const get=id=>{assert.ok(elements.has(id),id);return elements.get(id)};
get('radius').value='1.5';
const document={createElement:element,getElementById:get};
const script=html.split('<script>')[1].split('</script>')[0];
const state={document};
runInNewContext(script+'\nthis.api={law,matches,next,position:()=>pos};',state,{timeout:3000});
const api=state.api;
assert.equal(get('biased').textContent,'53.93%');
assert.equal(get('plain').textContent,'58.62%');
assert.ok(get('decision').textContent.startsWith('Yes'));
assert.equal(get('chance').textContent,'11.90%');
const event={pointerId:1,preventDefault(){}};
get('handle2').onpointerdown(event);
get('handle2').onpointermove({...event,clientX:470,clientY:0});
assert.ok(get('decision').textContent.startsWith('No'));
assert.equal(api.position()[2][0],1);
get('handle2').onkeydown({...event,key:'ArrowLeft'});
assert.equal(api.position()[2][0],.98);
for(let i=50;i<=200;i++){
  const a=i/100;
  get('radius').value=String(a);get('radius').oninput();
  const [u,v]=api.law(a);
  assert.ok(0<=u&&u<=v&&v<=1);
  assert.equal(u===v,a<=1||a===2);
  // Independently integrate the positive quadrant by vertical fibers.
  const x=Math.min(a,1), t=Math.max(a-1,0);
  const p=t+a*(x-t)-(x*x-t*t)/2;
  const m=t**3+a*(x**3-t**3)-.75*(x**4-t**4);
  assert.ok(Math.abs(u-m*m)+Math.abs(v-p**4)<1e-12);
}
get('draw').onclick();
get('accepted').onclick();
assert.ok(api.matches(api.position()));
get('reset').onclick();
assert.equal(get('limit').textContent,'1.50');
assert.ok(!api.matches([[1,0],[.4,0],[.2,.2],[0,.3]]));
let hits=0;
const trials=100000;
for(let n=0;n<trials;n++){
  const p=api.next();
  if(api.matches(p)){
    hits++;
    const limit=Math.max(...p.slice(0,2).map(([x,y])=>Math.abs(x)+Math.abs(y)));
    for(const [x,y] of p.slice(2))assert.ok(Math.abs(x)+Math.abs(y)<=limit+1e-12);
  }
}
assert.ok(Math.abs(hits/trials-1/18)<.004);
console.log('151 exact-formula comparisons, reset, drag, keyboard, random draw and acceptance checks passed');
console.log(hits,'accepted draws in',trials,'trials, no containment failures');
