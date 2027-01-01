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
console.log("Matched 420 Lean darts, "+checked+" moves, undo and 840 cycle bounds.");
