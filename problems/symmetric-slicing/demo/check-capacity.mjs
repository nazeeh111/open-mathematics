/** Replay the offline channel calculator with known powers and both units. */
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { runInNewContext } from 'node:vm';
const read=path=>readFileSync(new URL(path,import.meta.url),'utf8');
const html=read("capacity.html");
const svg=read("capacity.svg").trim();
const script=html.split('<script>')[1].split('</script>')[0];
assert(html.includes(svg));
assert(!/<(?:script|img|iframe|link)\b[^>]*?(?:src|href)=/i.test(html));
const ids=new Map();
for(const [,id] of html.split("<script>")[0].matchAll(/\bid="([^"]+)"/g)){
  assert(!ids.has(id),id);
  ids.set(id,{value:"",clientWidth:800,attributes:{},setAttribute(k,v){this.attributes[k]=v}});
}
const find=id=>{assert(ids.has(id),id);return ids.get(id)};
find("power").value="4";
let resize;
const ctx={document:{getElementById:find},window:{addEventListener(type,cb){assert.equal(type,"resize");resize=cb}}};
runInNewContext(script+'\nthis.test={point,solve,chart,data,limitNats};',ctx,{timeout:12000});
const {point,solve,chart,data,limitNats}=ctx.test;
assert.equal(find("graph").innerHTML,svg);
assert.equal(find("gainValue").textContent,"0.176485137");
assert.equal(find("powerValue").textContent,"4.00");
const values=read("../evidence/uniform_channel.txt");
const rows=[...values.matchAll(/power\s+(\d+)\s+v\s+([\d.]+)\s+capacity\s+([\d.]+)\s+gain\s+([\d.]+)/g)];
assert.equal(rows.length,4);
for(const [,s,v,c,gain] of rows){
  const current=solve(+s);
  assert(Math.abs(point(+v).s-Number(s))<1e-10);
  assert(Math.abs(current.gain-Number(gain))<6e-11);
  assert(Math.abs(current.gain+Math.log1p(+s)/2-Number(c))<6e-11);
}
const certified=read("../evidence/capacity.txt");
const bounds=[...certified.matchAll(/s = (\d+) interval \[ (\d+) , (\d+) \] \/ 10\^ (\d+)/g)];
assert.equal(bounds.length,4);
for(const [,s,low,high,k] of bounds){
  const current=solve(+s);
  assert(current.gap*10**k>=+low&&current.gap*10**k<=+high);
}
for(const k of ["s","gain","gap"]){
  for(let i=1;i<data.length;i++){
    assert(k==="gap"?data[i][k]<data[i-1][k]:data[i][k]>data[i-1][k]);
  }
}
let last=Infinity;
for(let i=0;i<=160;i++){
  const s=i/20;
  const p=solve(s);
  assert(Math.abs(s-p.s)<1e-11&&p.gap>0&&p.gap<last);
  last=p.gap;
  assert(Math.abs(p.gain+p.gap-limitNats)<1e-14);
  find("power").value=String(s);
  find("power").oninput();
  assert.equal(find("scope").textContent.includes("greatest capacity"),s>=4);
  assert.equal(find("powerValue").textContent,s.toFixed(2));
  assert(!/NaN|Infinity|undefined/.test(find("graph").innerHTML));
}
for(const width of [272,288,360,519,520,720,800]){
  find("graph").clientWidth=width;
  resize();
  for(const mode of ["gap","gain"])for(const unit of ["nats","bits"]){
    find(mode).onclick();find(unit).onclick();
    assert.equal(find(mode).attributes["aria-pressed"],"true");
    assert.equal(find(unit).attributes["aria-pressed"],"true");
    for(const [id,s] of [["one",1],["four",4],["eight",8]]){
      find(id).onclick();
      assert.equal(find("graph").innerHTML,chart(width,s,mode,unit==="bits",solve(s)));
      assert.equal(find("gainValue").textContent,(solve(s).gain*(unit==="bits"?1/Math.LN2:1)).toFixed(9));
    }
  }
}
console.log("capacity calculator passed, 161 powers, 7 widths, 2 scales and 2 units");
console.log("all 4 Gaussian-sum checks and 4 rational enclosures matched");
