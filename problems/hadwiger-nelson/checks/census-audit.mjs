// An independent audit of the cover census. No input transition tables.
// Use two pentagons and two poles for the base, enumerate gluing permutations
// off a dual spanning tree, and find quotients by closing pair identifications.
import { readFileSync } from 'node:fs';
import { deepStrictEqual as same, ok } from 'node:assert/strict';

const record = JSON.parse(readFileSync(new URL('./census.json', import.meta.url)));
const seq = n => Array.from({length:n}, (_,i) => i);
const sorted = xs => [...xs].sort((a,b) => a-b);
const range = seq(12);
const top = i => 1+(i+5)%5, bottom = i => 6+(i+5)%5;
const around = [seq(5).map(top)];
for (let i=0;i<5;i++) around.push([0,top(i-1),bottom(i-1),bottom(i),top(i+1)]);
for (let i=0;i<5;i++) around.push([top(i+1),top(i),bottom(i-1),11,bottom(i+1)]);
around.push(seq(5).map(i=>bottom(5-i)));
const vertex = d => Math.floor(d/5);
const R = seq(60).map(d => d%5===4 ? d-4 : d+1);
const S = seq(60).map(d => {
  const u=vertex(d), v=around[u][d%5];
  return 5*v+around[v].indexOf(u);
});
const faces = seq(60).map(x=>[x,R[S[x]],R[S[R[S[x]]]]])
  .filter(([x,y,z])=>x<y && x<z).map(f=>f.map(vertex));
same(faces.length,20);

function action(r,s) {
  const darts = seq(r.length);
  same(sorted(r),darts);
  same(sorted(s),darts);
  const at = r.map(()=>-1), stars = [];
  for (const x of darts) {
    if (at[x]!==-1) continue;
    let y=x, v=[];
    do {
      ok(at[y]===-1);
      at[y]=stars.length;
      v.push(y);
      y=r[y];
    } while (y!==x);
    ok(10%v.length===0);
    stars.push(v);
  }
  const centre=d=>5%stars[at[d]].length!==0;
  for (const x of darts) {
    same(s[s[x]],x);
    same(r[s[r[s[r[s[x]]]]]],x);
    ok(!centre(x)||!centre(s[x]));
  }
  const all = new Set([0]);
  for (const i of all) { all.add(r[i]); all.add(s[i]); }
  same(all.size,r.length);
  return {r,s,darts,at,stars,centre};
}

// Construct maps from prescribed images of one point. A conflicting
// forced image ends a trial immediately.
function* isos(A,B) {
  if (A.r.length!==B.r.length) return;
  next: for (const j of B.darts) {
    const m = [j], seen=[0];
    for (const x of seen) {
      for (const [y,z] of [[A.r[x],B.r[m[x]]],[A.s[x],B.s[m[x]]]]) {
        if (m[y]===undefined) { m[y]=z; seen.push(y); }
        else if (m[y]!==z) continue next;
      }
    }
    same(new Set(m).size,A.r.length);
    yield m;
  }
}
const iso = (a,b)=>!isos(a,b).next().done;
const I=action(R,S);
const perms = Array.from(isos(I,I), m => range.map(i=>vertex(m[5*i])));
same(perms.length,60);

// b[i] counts transpositions in the return permutation over i.
// Only the face constraints are used to prune this enumeration.
function profiles(k) {
  const found=new Set();
  function visit(b,remaining) {
    if (remaining<0 || remaining>(12-b.length)*Math.floor(k/2)) return;
    if (b.length===12) {
      found.add(perms.map(p=>p.map(i=>b[i]).join('')).sort()[0]);
      return;
    }
    for (let x=0;x<=Math.floor(k/2);x++) {
      if (x && faces.some(f=>f.includes(b.length) &&
          2*f.reduce((v,j)=>v+(b[j]??0),x)>k)) continue;
      visit([...b,x],remaining-x);
    }
  }
  visit([],2*k-2);
  return [...found].sort().map(s=>[...s].map(Number));
}

const compose=(p,q)=>q.map(i=>p[i]);
const inverse=p=>p.map((_,i)=>p.indexOf(i));
const models=[I];

function smallCovers(k) {
  const id=seq(k), choices=[];
  function involutions(a) {
    if (a.length<k) {
      for (const i of id) if(!a.includes(i)) involutions([...a,i]);
    } else if (a.every((x,i)=>a[x]===i)) {
      const b=a.filter((x,i)=>i<x).length;
      (choices[b]??=[]).push(a);
    }
  }
  involutions([]);
  let tried=0, passed=0;
  const profilesK=profiles(k);
  for (const b of profilesK) {
    // Give a common numbering to the k copies of each oriented face
    // along every dual edge outside a chosen primal spanning tree.
    const root=b.includes(1)?b.indexOf(1):b.indexOf(2);
    const seen=[root], peel=[];
    for (const x of seen) {
      for (const y of around[x]) {
        if (seen.includes(y)) continue;
        seen.push(y);
        const j=around[y].indexOf(x);
        peel.push(seq(5).map(h=>5*y+(j+h)%5));
      }
    }
    same(peel.length,11);
    const change=R.map(()=>id);
    function assign(n) {
      // The fifth-power product at a leaf has just one unknown
      // factor, the crossing towards its parent.
      if (n>=0) {
        const [d,...other]=peel[n];
        const tail=other.reduce((a,x)=>compose(change[x],a),id);
        for (const p of choices[b[vertex(d)]]) {
          change[d]=compose(inverse(tail),p);
          change[S[d]]=inverse(change[d]);
          assign(n-1);
        }
        return;
      }
      tried++;
      const p=seq(5).reduce((a,i)=>compose(change[5*root+i],a),id);
      if (!choices[b[root]].some(q=>q.every((x,i)=>p[i]===x))) return;
      const orbit=new Set([0]);
      for (const j of orbit) for (const g of change) orbit.add(g[j]);
      if (orbit.size<k) return;
      const lift=f=>f.flatMap((d,i)=>change[i].map(j=>k*d+j));
      const r=lift(R),s=lift(S);
      const high=r.map((y,x)=>r[r[r[r[y]]]]!==x);
      if(s.some((y,x)=>high[x]&&high[y])) return;
      passed++;
      const A=action(r,s);
      if (!models.some(B=>iso(A,B))) models.push(A);
    }
    assign(10);
  }
  console.log('degree',k,'profiles',profilesK.length,'assignments',tried,'accepted',passed);
}
smallCovers(2);
smallCovers(4);

// At degree seven the ordinary word records the five neighbouring
// vertex types, cyclically, starting across the current dart.
function saturated() {
  const words=seq(32).map(x=>x.toString(2).padStart(5,'0'))
    .filter(w=>w.split('1').length===3 && !(w+w).includes('11'));
  same(words.length,5);
  const rot=words.map(w=>words.indexOf(w.slice(1)+w[0]));
  const flip=words.map(w=>w[0]==='1'?-1:words.findIndex(v=>
    v[0]==='0' && v[1]===w[4] && v[4]===w[1]));
  for (let j=0;j<5;j++) if (words[j][0]==='1') {
    flip[j]=flip.length;
    flip.push(j);
  }
  // Recover rotation at centres from r = s r^{-1} s r^{-1} s.
  const back=inverse(rot);
  for (const i of [5,6]) rot[i]=flip[back[flip[back[flip[i]]]]];
  return action(R.flatMap(v=>rot.map(i=>7*v+i)),S.flatMap(v=>flip.map(i=>7*v+i)));
}
models.push(saturated());
same(models.length,6);

function diam(A,weighted) {
  const {stars,at,s,centre}=A;
  const n=stars.length;
  const D=stars.map((edges,i)=>seq(n).map(j=>i===j?0:Infinity));
  for(const i of A.darts) if(at[i]!==at[s[i]]) D[at[i]][at[s[i]]]=
    weighted ? (centre(i)||centre(s[i]) ? 11 : 6) : 1;
  for (let u=0;u<n;u++) for (let i=0;i<n;i++) for (let j=0;j<n;j++)
    D[i][j]=Math.min(D[i][j],D[i][u]+D[u][j]);
  return Math.max(...D.flat());
}

// Enumerate all invariant equivalences whose classes meet a base
// fibre at most once. Merging two darts forces a merger under each
// of the two moves. No subgroup enumeration is involved.
function congruences(A,k) {
  const {r,s,darts}=A;
  function close(relation,pairs) {
    const parent=relation.slice();
    function find(i) {
      while (parent[i]!==i) { parent[i]=parent[parent[i]]; i=parent[i]; }
      return i;
    }
    while(pairs.length) {
      const [x,y]=pairs.pop(), a=find(x), b=find(y);
      if (a===b) continue;
      if (Math.floor(a/k)===Math.floor(b/k)) return null;
      parent[Math.max(a,b)]=Math.min(a,b);
      pairs.push([r[a],r[b]],[s[a],s[b]]);
    }
    const v=darts.map(find);
    for (let i=0;i<v.length;i+=k)
      if (new Set(v.slice(i,i+k)).size!==k) return null;
    return v;
  }
  const minimal=[];
  for(let i=1;i<darts.length;i++) {
    const v=close(darts,[[0,i]]);
    if (v) minimal.push(i);
  }
  const list=[darts],found=new Set([darts.join(',')]);
  for (const eq of list) {
    for (const j of minimal) {
      if (eq[j]===0) continue;
      const v=close(eq,[[0,j]]);
      if(!v) continue;
      const key=v.join(',');
      if(!found.has(key)) { found.add(key); list.push(v); }
    }
  }
  return list.map(e=>{
    const roots=darts.filter(i=>e[i]===i);
    const move=f=>roots.map(x=>roots.indexOf(e[f[x]]));
    return action(move(r),move(s));
  });
}
const unique=[], rows=[];
for (const A of models) {
  const k=A.r.length/60, group=[...isos(A,A)];
  const deck=group.filter(p=>p.every((d,i)=>Math.floor(d/k)===Math.floor(i/k)));
  const forms=[], q=congruences(A,k);
  for(const X of q) if(!forms.some(Y=>iso(X,Y))) {
    ok(!unique.some(Y=>iso(X,Y)));
    forms.push(X);
    unique.push(X);
  }
  const row=[k,group.length,deck.length,q.length,A.stars.length,diam(A,false),diam(A,true),
    forms.map(X=>[X.r.length,X.stars.length,diam(X,false),diam(X,true)]).sort()];
  rows.push(row);
}
const numeric=(a,b)=>a[6]-b[6];
const claimed=record.models.map(m=>[m.degree,m.automorphisms,m.kernel,m.admissible,
  m.vertices,m.distance[0],m.weight[0],m.quotients.map(x=>[x.order,x.vertices,x.distance[0],x.weight[0]]).sort()]);
same(rows.sort(numeric),claimed.sort(numeric));
same(unique.length,record.types);
same(sorted(unique.map(A=>A.r.length)),record.by_size.flatMap(([n,c])=>Array(c).fill(n)));
console.log(models.length,'covers,',unique.length,'types,',record.by_size.length,'sizes');
console.log('maximum diameters',Math.max(...rows.map(m=>m[5])),Math.max(...rows.map(m=>m[6])));
