/** Reconstruct the directed-edge action from the standalone figure. */
import {readFileSync} from "node:fs";
import {strict as assert} from "node:assert";
import vm from "node:vm";

const read = path => readFileSync(new URL(path,import.meta.url),"utf8");
const html = read("../orbit.html");
const scripts = Array.from(html.matchAll(/<script>([\s\S]+?)<\/script>/g),m=>m[1]);
assert.equal(scripts.length,2);
const ids = new Set(Array.from(html.matchAll(/\sid="([^"]+)"/g),m=>m[1]));
const elements = new Map();
const document = {createElement(){return {setAttribute(k,v){this[k]=v},addEventListener(t,fn){this[t]=fn}}},getElementById(k){
  assert(ids.has(k),k);
  if(!elements.has(k)) elements.set(k,{
    addEventListener(t,f){this[t]=f},appendChild(){},
    setAttribute(key,value){this[key]=value}
  });
  return elements.get(k);
}};
const world = vm.createContext({document});
const run = src=>vm.runInContext(src,world);
run(scripts.join("\n"));
const {mesh,draw,cycleBounds} = run("({mesh,draw,cycleBounds})");
const {darts,r,s,t,iterate,link,faces,xyz,plus,dot,cross,scale} = mesh;
const lean=read("../lean/Sharp.lean");
function table(name){
  const block=lean.split("private def "+name+" : Dart → Dart := readEntry ")[1].split("\n\n")[0];
  const out=JSON.parse(block).flat();
  assert.equal(out.length,420);
  return out;
}
const turn=table("turn"),flip=table("cross"),parent=table("parent");
assert.equal(faces.length,140);
assert.equal(xyz.length,72);
for(const [i,j,k] of faces){
  const [a,b,c]=[xyz[i],xyz[j],xyz[k]];
  assert(dot(cross(plus(b,scale(a,-1)),plus(c,scale(a,-1))),a)>0);
}
const modelSizes=run("actions.map(a=>a.name+' '+a.n).sort().join(',')");
const census=JSON.parse(read("census.json"));
const expected=census.models.flatMap(m=>m.quotients.map(q=>
  m.model.replace("2","₂").replace("3","₃").replace("4","₄")+" "+q.order));
assert.equal(modelSizes,expected.sort().join(','));
assert.equal(expected.length,32);
const deficit=new Map();
let checked=0;
for(let i=0;i<420;i++){
  assert.equal(r(i),turn[i]);
  assert.equal(s(i),flip[i]);
  if(i) assert(parent[i]<i && [r(parent[i]),s(parent[i])].includes(i));
  assert.equal(iterate(t,i,3),i);
  const [u,v]=darts[i], ring=link(u);
  assert(ring.includes(v));
  assert.equal(ring.length,u<12?10:5);
  assert.equal(ring.filter(j=>j<12).length,u<12?0:2);
  for(let j=0;j<ring.length;j++)assert(ring[j]>=12||ring[(j+1)%ring.length]>=12);
  draw(i);
  const loss=420-faces.filter(f=>f.includes(u)).reduce((a,f)=>
    a+(u<12?40:f.some(j=>j<12)?85:70),0);
  assert.equal(loss,2*ring.length);
  assert.equal(elements.get("defect").textContent.endsWith("= "+loss+" for "+ring.length+" darts."),true);
  deficit.set(u,loss);
  for(const key of ["globe","link","statement","current"]){
    const out=elements.get(key).innerHTML;
    assert(out.length>0&&!/NaN|undefined|Infinity/.test(out));
  }
  const at=()=>run("active");
  for(const [id,want] of [["turn",r(i)],["reverse",s(i)],["face",t(i)],["five",iterate(r,i,5)]]){
    elements.get(id).click();
    assert.equal(at(),want);
    elements.get("back").click();
    assert.equal(at(),i);
    checked++;
  }
}
assert.equal(deficit.size,72);
assert.equal([...deficit.values()].reduce((a,b)=>a+b,0),840);
elements.get("start").click();
assert.equal(run("active"),2);
assert(elements.get("back").disabled);
for(let n=1;n<=840;n++){
  const bound=cycleBounds(n);
  if(n>420)assert(bound.min>bound.max);
  if(n===420)assert.equal(bound.min,bound.max);
  elements.get("size").input({target:{value:String(n)}});
  assert.equal(elements.get("sizeOut").value,String(n));
}
const sizes=JSON.parse(read("sizes.json")).orbits;
const choices=run("choices");
assert.equal(choices.length,22);
for(const b of choices){
  b.click();
  assert.equal(elements.get("sizeOut").value,b.textContent);
  assert.equal(b["aria-pressed"],"true");
  assert.equal(sizes[b.textContent].turn.length,Number(b.textContent));
}
elements.get("gap").click();
assert.match(elements.get("sizeDetail").textContent,/deficit of two/);
elements.get("more").click();
assert.match(elements.get("conclusion").textContent,/Impossible/);
elements.get("max").click();
assert.match(elements.get("conclusion").textContent,/Equality/);
console.log("Matched 420 Lean darts, "+checked+" moves, undo, 72 angle deficits, 32 quotient sizes and 840 cycle bounds.");

const {dartType,short,light,centres,positions,connectors}=run("({dartType,short,light,centres,positions,connectors})");
const R=[4,0,1,2,3,6,5],S=[5,2,1,6,4,0,3],freq=Array(7).fill(0);
for(let i=0;i<420;i++){
  const j=dartType(i);
  freq[j]++;
  assert.equal(dartType(r(i)),R[j]);
  assert.equal(dartType(s(i)),S[j]);
}
assert.deepEqual(freq,Array(7).fill(60));
assert.equal(positions.size,12);
assert.equal(connectors.size,19);
for(const [record,weighted,steps,length] of [[short,false,6,66],[light,true,7,62]]){
  assert.equal(record.dist[0],0);
  assert.equal(record.dist[11],weighted?62:6);
  assert.equal(record.route.length,steps+1);
  let sum=0;
  for(const [u,v] of darts) {
    const cost=weighted?(u<12||v<12?11:6):1;
    assert(Math.abs(record.dist[u]-record.dist[v])<=cost);
    assert(positions.has(light.dist[u]));
    assert.equal(centres.has(light.dist[u]),u<12);
    if(u!==0)assert(link(u).some(w=>record.dist[w]+(weighted?(u<12||w<12?11:6):1)===record.dist[u]));
  }
  for(let t=1;t<record.route.length;t++){
    const a=record.route[t-1],b=record.route[t];
    assert(link(a).includes(b));
    sum+=a<12||b<12?11:6;
  }
  assert.equal(sum,length);
  elements.get(weighted?'leastWeight':'leastEdges').click();
  assert.equal(elements.get(weighted?'leastWeight':'leastEdges')['aria-pressed'],"true");
  assert(elements.get('pathCost').innerHTML.endsWith('<b>'+length+'</b></span>'));
  for(const id of ['pathWide','pathMobile']){
    const h=elements.get(id).innerHTML;
    assert(!/NaN|Infinity|undefined/.test(h));
    assert.equal((h.match(/<circle /g)||[]).length,12);
    assert.equal((h.match(/stroke-width="5"/g)||[]).length,steps);
  }
}
console.log("Seven types of 60 darts. Six steps weigh 66 and seven steps weigh 62.");
