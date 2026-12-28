// Run with node verify.mjs. Uses only exact integer predicates.
import assert from 'node:assert/strict'

const range = n => Array.from({length: n}, (_, i) => i)
function subsets(a,k) {
  if (k===0) return [[]]
  if (a.length<k) return []
  return a.flatMap((x,i) => subsets(a.slice(i+1), k-1).map(b => [x, ...b]))
}
function determinant(A) {
  if (A.length===1) return A[0][0]
  return A[0].reduce((r,t,i) => r+(i%2?-1n:1n)*t*
    determinant(A.slice(1).map(row => row.filter((_,j) => j!==i))), 0n)
}
const sort = a => [...a].sort((x,y) => x-y)
const key = a => sort(a).join(',')
const common = (a,b) => a.filter(x => b.includes(x))
const data = [
 [0,0,0], [100000,0,0], [0,100000,0], [31334,12789,-20721],
 [42929,8510,-17094], [51007,6464,-14174], [92743,3962,-6921],
 [85935,7109,-10990], [63829,8085,-14621], [77983,6095,-11642],
 [82587,5438,-10386], [80966,5924,-11169]
]
const P = [...data.map(([X,Y,h]) => [X,Y,100000,100000+h].map(BigInt)), [0n,0n,0n,1n]]
const sites = range(12), apex=12
assert.ok(P.every(row=>row[3]>0n))
assert.ok(data.slice(3).every(([x,y,h])=>h<0&&x>0&&y>0&&x+y<100000))
const sign = a => {
  const d = determinant(a.map(i => P[i]))
  assert.notEqual(d,0n)
  return d<0n?-1:1
}
const planar = a => sign([...a,apex]) // May differ from ordinary planar orientation by a common sign.
const all = subsets(range(13),4)
for (const t of all) sign(t)
function facets(V) {
  return subsets(V,3).filter(t =>
    new Set(V.filter(v=>!t.includes(v)).map(v=>sign([...t,v]))).size===1)
}
const U = i => 1+i%5, L = i => 6+i%5
const F = range(5).flatMap(i => [
  [0,U(i),U(i+1)], [U(i),L(i),U(i+1)],
  [L(i),L(i+1),U(i+1)], [11,L(i+1),L(i)]
])
assert.deepEqual(facets(sites).map(key).sort(), F.map(key).sort())
assert.deepEqual(facets(range(13)).map(key).sort(),
  [...F.slice(1), [12,0,1], [12,1,2], [12,2,0]].map(key).sort())
assert.equal(F[0].join(''),'012')
assert.ok(F.slice(1).every(t=>planar(t)===-planar(F[0])))
const links = sites.map(i => {
  const pairs = F.filter(t => t.includes(i)).map(t =>
    [t[(t.indexOf(i)+1)%3],t[(t.indexOf(i)+2)%3]])
  const L=[pairs[0][0]]
  while (L.length<5) L.push(pairs.find(p=>p[0]===L.at(-1))[1])
  assert.equal(new Set(L).size,5)
  return L
})
for (const L of links) for (const i of range(5)) {
  assert.ok(!links[L[i]].includes(L[(i+2)%5]))
}
for (const [u,v] of subsets(sites,2)) if (!links[u].includes(v)) {
  const C=common(links[u],links[v])
  assert.ok(C.length<=2)
  if (C.length===2) assert.ok(links[C[0]].includes(C[1]))
}
for (let r=0;r<=4;r++) for (const removed of subsets(sites,r)) {
  const left = sites.filter(i=>!removed.includes(i)), seen = new Set([left[0]])
  for (const i of seen) for (const j of links[i]) if (left.includes(j)) seen.add(j)
  assert.equal(seen.size,left.length)
}
console.log(all.length,'nonzero determinants. Both hulls, 5-connectivity and common-neighbor tests pass.')

// The required sign of each unfilled face is the initial oriented boundary
// coefficient less contributions from cells chosen so far. Every subdivision
// must occur in this search because it cancels every internal triangle once.
function candidates(v) {
  const L = links[v]
  function boundary(t) {
    const o = sign(t)
    return t.map((_,i) => [key(t.filter((_,j)=>j!==i)), i%2?-o:o])
  }
  const need = new Map()
  for (let i=0;i<5;i++) for (const [f,s] of boundary(sort([apex,v,L[i],L[(i+1)%5]]))) {
    if (need.has(f)) { assert.equal(need.get(f),-s); need.delete(f) }
    else need.set(f,s)
  }
  assert.equal(need.size,10)
  const cells = subsets(sort([apex,v,...L]),4).map(t=>({t, faces:boundary(t)}))
  const out = []
  function search(open,closed,chosen) {
    if (open.size===0) { out.push(chosen); return }
    const legal = cells.filter(c=>c.faces.every(([f,s])=>
      !closed.has(f) && (!open.has(f) || open.get(f)===s)))
    let choices
    for (const f of open.keys()) {
      const list = legal.filter(c => c.faces.some(([g])=>f===g))
      if (!list.length) return
      if (!choices || list.length<choices.length) choices=list
    }
    for (const c of choices) {
      const active=new Map(open), sealed=new Set(closed)
      for (const [f,s] of c.faces) {
        if (active.delete(f)) sealed.add(f)
        else active.set(f,-s)
      }
      search(active,sealed,[...chosen,c.t])
    }
  }
  search(need,new Set(),[])
  return out
}
function pairCover(cells,owners,pairs) {
  const n=cells.length
  const A=cells.map(t=>range(n).filter(j=>common(t,cells[j]).length===3))
  const seen=new Set()
  function walk(i,v) {
    if (seen.has(v)) return false
    seen.add(v)
    let ok
    if (v===owners[pairs[i][1]]) {
      ok = i===1 ? seen.size===n : walk(1,owners[pairs[1][0]])
    } else ok = A[v].some(u=>walk(i,u))
    seen.delete(v)
    return ok
  }
  return walk(0,owners[pairs[0][0]])
}
const bad = {}, geometricFailures = {}
for (const v of [3,4,6,11]) {
  const L=links[v]
  const turn = (i,j,k) => planar([L[i%5],L[j%5],L[k%5]])
  const side = planar([L[0],L[1],v])
  const fans = range(5).filter(i=>[1,2,3].every(d=>turn(i,i+d,i+d+1)===side))
  const c = fans[0]
  const roots = [1,2,3].map(d=>[c,(c+d)%5,(c+d+1)%5]).filter(t=>
    t.every((i,j)=>planar([L[i],L[t[(j+1)%3]],v])===side))
  const expected = {3:[1,'014'],4:[4,'014'],6:[4,'014'],11:[0,'023']}[v]
  assert.deepEqual(fans,[expected[0]])
  assert.deepEqual(roots.map(t=>sort(t).join('')),[expected[1]])
  const ears = [(c+1)%5,(c+4)%5].filter(i=>!roots[0].every(j=>
    [i,(i+1)%5,(i+4)%5].includes(j)))
  const geometricMisses = range(5).filter(i=>![i,(i+1)%5].some(j=>ears.includes(j)))
  const allCells=candidates(v)
  assert.equal(allCells.length,v===11?5:4)
  const owners = allCells.map(C=>range(5).map(i=>{
    const a=C.findIndex(t=>[apex,L[i],L[(i+1)%5]].every(u=>t.includes(u)))
    assert.ok(a>=0)
    return a
  }))
  const misses = range(5).filter(i=>{
    const pairs=[[1,2],[3,4]].map(p=>p.map(x=>(x+i)%5))
    return !allCells.some((C,j)=>pairCover(C,owners[j],pairs))
  })
  assert.deepEqual(misses,geometricMisses)
  geometricFailures[v]=misses
  bad[v] = range(5).filter(j => misses.includes(j) || misses.includes((j+4)%5))
  console.log({v,L,fan:c,root:expected[1],ears,candidates:allCells.length,forbiddenUnusedPorts:misses,badSingletonPositions:bad[v]})
}

// Figure 3 uses normalized drawings. Multiply the right drawing by five
// before testing it to make every coordinate integral.
function orient2d([ax,ay],[bx,by],[cx,cy]) {
  const d=(bx-ax)*(cy-ay)-(by-ay)*(cx-ax)
  assert.ok(Number.isSafeInteger(d)&&d!==0)
  return Math.sign(d)
}
for(const [v,Z] of [
  [3,[[0,0],[8,13],[20,-3],[15,-1],[10,0],[6,4]]],
  [11,[[0,40],[40,-5],[10,0],[-10,0],[-40,-5],[0,11]]]
]) {
  const labels=[...links[v],v]
  for (const t of subsets(range(6),3)) {
    assert.equal(orient2d(...t.map(i=>Z[i])),planar(t.map(i=>labels[i])))
  }
}
// Figure 4. Coordinates are multiplied by 100.
const drawing=[[0,0],[740,0],[370,380],[240,90],[560,60],[390,220],[400,124]]
for(let i=3;i<=6;i++){
  const [a,b,c,d]=drawing.slice(i-3,i+1)
  const sign=orient2d(a,b,c)
  for(const [x,y] of [[a,b],[b,c],[c,a]])assert.equal(orient2d(x,y,d),sign)
}
console.log('All 40 link drawing orientations and four interior insertions pass.')

// Local matchings. In a trace, digit i denotes the side i--(i+1).
// In a cap prescription, an edge such as 25 denotes its two endpoint sites.
const pair = (x,y) => sort([x,y]).join('')
const normalize = pairs => pairs.map(([i,j]) => pair(i,j)).sort().join('/')
const read = trace => trace.split('/').map(s => [...s].map(Number))
const M = i => normalize([[1,2],[3,4]].map(q => q.map(j => (i+j)%5)))
const N = i => normalize([[1,4],[2,3]].map(q => q.map(j => (i+j)%5)))
const commonTraces = ['03','14',M(0),M(4)]
const extras = [N(0),N(4),M(1),M(3)]
const types = {
  F: [...commonTraces,'04','13',N(1),N(3)],
  E: [...commonTraces,...extras,'01','34'],
  C: [...commonTraces,...extras,'04',N(1),N(3)]
}
const allTraces = [...new Set(Object.values(types).flat())].sort()
assert.equal(allTraces.length,14)
const fan = c => [1,2,3].map(j=>[c,(c+j)%5,(c+j+1)%5])
const triangles = list => list.split(' ').map(t=>[...t].map(Number))
const rim = ['01','12','23','34','04']
const Epatch = triangles('014 125 235 345 415')
const cap = triangles('012 026 625 523 534 546 640')

// Test degree two at the triangle nodes, counting the external contacts.
// A selected component wholly within the cap would be a closed circuit.
function diskTraces(T,sides,colors,rule) {
  const edges = [...new Set(T.flatMap(t=>subsets(t,2).map(e=>pair(...e))))]
  const own = e=>range(T.length).filter(i=>[...e].every(x=>T[i].includes(+x)))
  const incidences = edges.map(own)
  for (const e of edges) {
    assert.equal(own(e).length,sides.includes(e)?1:2)
    assert.notEqual(colors[e[0]],colors[e[1]])
  }
  assert.ok(sides.every(e=>edges.includes(e)))
  let omit = []
  if (rule) {
    const [site,a,b,kind] = rule
    omit = [a,b]
    // A rim edge meets the specified site. A spoke is across the far
    // side of a triangle at the site. Test the hypotheses of the
    // two-prescription theorem. Spoke-spoke tests use a chordless exterior.
    assert.ok(!common(own(a),own(b)).length)
    const isRim = e => e.includes(String(site))
    for (const e of omit) {
      assert.ok(edges.includes(e))
      if (!isRim(e)) assert.equal(own(e).filter(i=>T[i].includes(site)).length,1)
    }
    assert.equal(omit.map(e=>isRim(e)?'R':'S').join(''),kind)
    if (kind==='RR') {
      const otherColor = e=>colors[e.replace(String(site),'')]
      assert.equal(otherColor(a),otherColor(b))
    }
    if (kind==='SS') {
      const four = [...a,...b].map(Number)
      assert.equal(new Set(four).size,4)
      assert.ok(subsets(four,2).filter(e=>edges.includes(pair(...e))).length<4)
    }
  }
  const hits = new Map()
  assert.ok(edges.length<30)
  const incident=range(T.length).map(j=>range(edges.length)
    .filter(i=>incidences[i].includes(j)))
  assert.ok(incident.every(t=>t.length===3))
  const forbidden=omit.reduce((mask,e)=>mask|(1<<edges.indexOf(e)),0)
  masks: for(let s=0;s<2**edges.length;s++) {
    if(s&forbidden)continue
    for(const [a,b,c] of incident) {
      if(((s>>a)&1)+((s>>b)&1)+((s>>c)&1)!==2)continue masks
    }
    const chosen = range(edges.length).filter(i=>s&(1<<i))
    const group=range(T.length)
    let closed=false
    for(const i of chosen)if(incidences[i].length===2) {
      const [a,b]=incidences[i].map(j=>group[j])
      if(a===b){closed=true;break}
      for(let j=0;j<group.length;j++)if(group[j]===a)group[j]=b
    }
    if(closed)continue
    const pairs=[...new Set(group)].map(g=>chosen
      .filter(i=>incidences[i].length===1&&group[incidences[i][0]]===g)
      .map(i=>sides.indexOf(edges[i])))
    assert.ok(pairs.every(p=>p.length===2))
    const t=normalize(pairs)
    hits.set(t,(hits.get(t)??0)+1)
  }
  return hits
}
const colors='0121201'
for(const [T,rule,expected] of [
  [fan(0),[0,'01','34','RS'],'14'],
  [fan(0),[0,'12','34','SS'],'04'],
  [fan(0),[0,'01','03','RR'],M(0)],
  [fan(0),[0,'03','12','RS'],N(1)],
  [cap,[2,'25','01','RS'],N(0)],
  [cap,[0,'12','46','SS'],M(1)]
]) {
  assert.deepEqual([...diskTraces(T,rim,colors,rule).keys()],[expected])
}
assert.deepEqual([...diskTraces(cap.slice(1),['02','23','34','04'],colors,
  [5,'35','26','RS']).keys()],['03/12'])
for (const [a,b,t] of [['15','35','01/23'],['25','45','03/12']]) {
  const r=diskTraces(Epatch.slice(1),['12','23','34','14'],colors,[5,a,b,'RR'])
  assert.deepEqual([...r.keys()],[t])
}
for (const [d,T] of [['F',fan(0)],['E',Epatch]]) {
  const t=diskTraces(T,rim,colors)
  assert.deepEqual([...t.keys()].sort(),[...types[d]].sort())
  assert.ok([...t.values()].every(c=>c===1))
}
// A chordless test disk. Replace 012,026 in the large cap by a
// relabeled copy of its six-triangle quadrangle.
const Cpatch=[...cap.slice(2),...triangles('018 817 712 726 768 860')]
const actualC=diskTraces(Cpatch,rim,colors+'02')
assert.ok(types.C.every(t=>actualC.has(t)))
console.log('Nine prescriptions and the three disk examples pass.')

// In the finite lower bound, certify each double passage M_i only when
// the spoke at one of the two ends of its omitted side can be flipped.
function trimmable(v,i) {
  const L=links[v]
  const [a,b,c]=[i+4,i,i+1].map(j=>L[j%5])
  return planar([a,c,b])!==planar([a,c,v]) &&
         planar([b,v,a])!==planar([b,v,c])
}
function status(v,h,t) {
  const i=range(5).find(i=>M(i)===t)
  if(i===undefined)return 'yes'
  const j=(i+h)%5
  if(trimmable(v,j)||trimmable(v,j+1))return 'yes'
  if(geometricFailures[v]?.includes(j))return 'no'
  return 'undecided'
}

// Retain the five unaffected triangles and regard the three disks as
// pieces with their allowed matchings. A side must be used on both
// pieces or on neither. Accepted matchings form one connected cycle.
function records(requests) {
  const outside=F.filter(t=>!requests.some(([v])=>t.includes(v)))
  assert.equal(outside.length,5)
  assert.equal(outside[0],F[0])
  const blocks=[]
  for (const [v,h] of requests) {
    const border=range(5).map(i=>key([links[v][(h+i)%5],links[v][(h+i+1)%5]]))
    blocks.push({border,options:allTraces.map(trace=>({
      trace,pairs:read(trace).map(p=>p.map(i=>border[i]))
    }))})
  }
  for(const t of outside) {
    const border=subsets(t,2).map(key)
    blocks.push({border,options:subsets(border,2).map(p=>({pairs:[p]}))})
  }
  const borders=blocks.flatMap(b=>b.border)
  assert.equal(new Set(borders).size,15)
  assert.ok(borders.every(e=>borders.filter(x=>x===e).length===2))
  const out=[]
  function visit(choices,used) {
    const k=choices.length
    if(k<blocks.length) {
      const {border,options}=blocks[k]
      for(const opt of options) {
        const active=opt.pairs.flat()
        if(border.some(e=>used.has(e)&&used.get(e)!==active.includes(e)))continue
        const next=new Map(used)
        for(const e of border)next.set(e,active.includes(e))
        visit([...choices,opt],next)
      }
      return
    }
    const pairs=choices.flatMap(c=>c.pairs)
    const adj=new Map()
    for(const [a,b] of pairs)for(const [x,y] of [[a,b],[b,a]]) {
      if(!adj.has(x))adj.set(x,[])
      adj.get(x).push(y)
    }
    assert.ok([...adj.values()].every(a=>a.length===2))
    const seen=new Set([pairs[0][0]])
    for(const e of seen)for(const f of adj.get(e))seen.add(f)
    if(seen.size!==adj.size)return
    const [a,b]=choices[3].pairs[0]
    const vertex=common(a.split(','),b.split(','))
    assert.equal(vertex.length,1)
    const traces=choices.slice(0,3).map(c=>c.trace)
    const answers=traces.map((t,i)=>status(...requests[i],t))
    out.push({turn:+vertex[0],traces,
      certified:answers.every(a=>a==='yes'),blocked:answers.includes('no')})
  }
  visit([],new Map())
  return out
}
const countTurns = rows=>range(3).map(i=>rows.filter(r=>r.turn===i).length)
const code = r=>r.turn+' '+r.traces.join(' ')

// A separate enumeration in the full triangle dual for each choice
// of the concrete F and E disks. Check individual signatures, including
// those that cannot lift. No test of geometric attainability is used here.
function expandedCycles(requests,word) {
  const T=F.filter(t=>!requests.some(([v])=>t.includes(v)))
  const piece=T.map(()=>-1)
  for(let i=0;i<requests.length;i++) {
    const [v,h]=requests[i]
    const labels=[...range(5).map(j=>links[v][(j+h)%5]),12+i]
    for(const tri of word[i]==='F'?fan(0):Epatch) {
      T.push(tri.map(j=>labels[j]))
      piece.push(i)
    }
  }
  const adj=T.map(t=>range(T.length).filter(j=>common(t,T[j]).length===2))
  assert.ok(adj.every(a=>a.length===3))
  const route=[0],cycles=[]
  function save() {
    const pairs=requests.map(()=>[])
    let entry
    for(let j=0;j<route.length;j++) {
      const i=route[j], k=route[(j+1)%route.length]
      if(piece[i]===piece[k])continue
      const e=common(T[i],T[k])
      function contact(r) {
        const [v,h]=requests[r]
        const port=links[v].findIndex((x,d,L)=>e.includes(x)&&e.includes(L[(d+1)%5]))
        assert.ok(port>=0)
        return (port+5-h)%5
      }
      if(piece[i]!==-1)pairs[piece[i]].push([entry,contact(piece[i])])
      if(piece[k]!==-1)entry=contact(piece[k])
    }
    const mark=common(common(T[route[1]],T[0]),T[route.at(-1)])
    assert.equal(mark.length,1)
    cycles.push(code({turn:mark[0],traces:pairs.map(normalize)}))
  }
  function search() {
    const a=route.at(-1)
    if(route.length===T.length) {
      if(route[1]<a&&adj[a].includes(0))save()
      return
    }
    for(const b of adj[a])if(!route.includes(b)){
      route.push(b);search();route.pop()
    }
  }
  search()
  return cycles.sort()
}

const words=Object.keys(types).flatMap(a=>Object.keys(types).flatMap(b=>
  Object.keys(types).map(c=>a+b+c)))
assert.equal(words.length,27)
const expected=[
  ['012123303021',6,4,'432',9,'ECF:1'],
  ['012123303102',6,1,'223',7,''],
  ['012132030132',4,4,'233',8,''],
  ['012132032031',4,1,'212',5,'CFE:2'],
  ['012312302301',3,4,'131',5,'FEF:0 FCF:0 EFF:1 EFC:1'],
  ['012312310302',3,1,'423',9,''],
  ['012313012023',3,0,'323',8,''],
  ['012313302021',3,4,'141',6,''],
  ['012323010123',11,2,'323',8,'EFF:1 EFC:1'],
  ['012323310102',6,2,'224',8,'']
]
let total=0,expanded=0,missing=0
function color(c) {
  const v=c.length
  if(v<sites.length) {
    for(let j=0;j<4;j++)if(links[v].every(u=>c[u]!==j))color([...c,j])
    return
  }
  const requests=sites.filter(u=>c[u]===3).map(u=>{
    const w=links[u].map(x=>c[x])
    const single=w.findIndex(x=>w.filter(y=>y===x).length===1)
    assert.ok(single>=0)
    assert.equal(w[(single+1)%5],w[(single+3)%5])
    assert.equal(w[(single+2)%5],w[(single+4)%5])
    return [u,single]
  })
  assert.equal(requests.length,3)
  const [name,site,h,fans,minimum,omitted]=expected[total++]
  assert.equal(c.join(''),name)
  assert.ok(requests.some(([x,j])=>x===site&&j===h))
  assert.ok(bad[site].includes(h))
  const all=records(requests)
  let least=Infinity
  const gaps=[]
  for(const word of words) {
    const selected=all.filter(r=>r.traces.every((t,i)=>types[word[i]].includes(t)))
    const good=selected.filter(r=>r.certified)
    const counts=countTurns(good)
    if(!word.includes('C')) {
      assert.deepEqual(expandedCycles(requests,word),selected.map(code).sort())
      expanded++
    }
    assert.ok(selected.some(r=>r.blocked))
    assert.ok(good.length>=5)
    assert.ok(counts.filter(n=>n>0).length>=2)
    least=Math.min(least,good.length)
    if(counts.includes(0)) {
      gaps.push(word+':'+counts.indexOf(0))
      missing++
    }
    if(word==='FFF') {
      assert.equal(selected.length,12)
      assert.deepEqual(countTurns(selected),[4,4,4])
      assert.equal(counts.join(''),fans)
    }
    if(name==='012312302301'&&['FFF','FEF'].includes(word)) {
      assert.ok(selected.every(r=>r.certified||r.blocked))
      if(word==='FEF') {
        assert.deepEqual(counts,[0,5,2])
        assert.deepEqual(countTurns(selected),[4,6,4])
        assert.deepEqual(selected.filter(r=>r.turn===0).map(code).sort(),[
          '0 01/23 14 13', '0 01/23 14/23 14',
          '0 12/34 12/34 01/24', '0 01/24 12/34 12/34'
        ].sort())
      } else assert.equal(good.length,5)
      console.log(name,word,'exactly',counts,'liftable at the three turns,',
                  selected.length-good.length,'blocked')
    }
  }
  assert.equal(least,minimum)
  assert.deepEqual(gaps.sort(),omitted.split(' ').filter(Boolean).sort())
  console.log(name,requests,'fan counts',fans,'minimum',least,'missing',omitted||'none')
}
color([0,1,2])
assert.equal(total,10)
assert.equal(expanded,80)
assert.equal(missing,8)
console.log('All 270 type choices pass. Direct dual comparison passes in 80 cases.')


// The genuine initial cone admits all three marked paths, independently.
const D=F.slice(1)
const graph=D.map(t=>range(D.length).filter(i=>common(t,D[i]).length===2))
function path(first,last) {
  const P=[first]
  function extend() {
    if (P.at(-1)===last) return P.length===D.length
    for (const u of graph[P.at(-1)]) if (!P.includes(u)) {
      P.push(u)
      if (extend()) return true
      P.pop()
    }
    return false
  }
  assert.ok(extend())
  return P.map(i=>i+1)
}
const port = i => D.findIndex(t=>t.includes(i)&&t.includes((i+1)%3))
const orders=[
  '16 12 8 4 5 2 3 19 15 11 7 6 9 10 13 14 17 18 1',
  '16 12 8 9 6 7 3 19 15 11 10 13 14 17 18 1 2 5 4',
  '1 2 3 7 11 10 13 14 15 19 18 17 16 12 8 9 6 5 4'
]
for (const [k,[i,j]] of subsets(range(3),2).entries()){
  const found=path(port(i),port(j)).join(' ')
  assert.equal(found,orders[k])
  console.log('Cone path',i,j,found)
}

// Recompute the pentagonal classification from the cyclic side positions.
// A failure of a single-pair trace requires different arc labels at
// consecutive root nodes of a three-node spine.
const five=range(5)

for (const last of [0,1]) {
  const h=3, rows=[]
  for(const c of five) {
    const T=fan(c)
    const own=i=>T.findIndex(t=>t.includes(i)&&t.includes((i+1)%5))
    const a=own(last),b=own(h)
    if(Math.abs(a-b)!==2)continue
    const sameArc=i=>i>last&&i<h
    const rest=five.filter(i=>i!==last&&i!==h)
    const arcs=T.map((_,j)=>sameArc(rest.find(i=>own(i)===j)))
    for(const j of [0,1])if(arcs[j]!==arcs[j+1])
      rows.push([c,sort(common(T[j],T[j+1])).join('')])
  }
  assert.deepEqual(rows.sort(),last===0?[[0,'03'],[2,'02'],[2,'24'],[4,'14']]:
                              [[0,'02'],[0,'03'],[2,'24'],[3,'13']])
  console.log('Possible failures for ports',last,h,rows)
}

// The following reproduces the incidence count in the family for small m.
// The manuscript's disjoint cliques argument covers all m.
for (let m=1;m<=4;m++) {
  const n=4*m+3
  const outer=[[0,1,2]]
  for(let v=3;v<n;v++) {
    const [a,b,c]=outer.pop()
    outer.push([a,b,v],[a,c,v],[b,c,v])
  }
  assert.equal(outer.length,8*m+1)
  if(m===1)assert.deepEqual(outer.filter(t=>!t.includes(3)),
    [[1,2,4],[2,4,5],[4,5,6]])
  let intact=outer.length,count=0
  function independent(chosen,start) {
    count++
    intact=Math.min(intact,outer.filter(t=>!t.some(v=>chosen.includes(v))).length)
    for(let j=start;j<n;j++)independent([...chosen,j],j+4)
  }
  independent([],3)
  assert.equal(intact,2*m+1)
  const actual=outer.flatMap((t,i)=>{
    const names=[...t,...range(9).map(j=>n+9*i+j)]
    return F.slice(1).map(f=>f.map(v=>names[v]))
  })
  const V=range(n+9*outer.length)
  assert.equal(V.length,76*m+12)
  const graph=V.map(()=>new Set())
  for(const t of [[0,1,2],...actual])for(const [a,b] of subsets(t,2)){
    graph[a].add(b);graph[b].add(a)
  }
  assert.equal(Math.max(...graph.map(x=>x.size)),24)
  assert.ok(V.slice(n).every(v=>graph[v].size===5))
  assert.equal(actual.length,2*V.length-5)
  for (const [u,v] of subsets(range(n),2)) assert.equal(graph[u].has(v),v-u<=3)
  console.log({m,sites:V.length,outerIndependentSets:count,minIntact:intact})
}


// A concrete 88-site seed for the large family. Points are integer
// triples (X,Y,H) before the map (X,Y,1)/(c+H). In these coordinates
// the apex tests reduce to projected area, and the remaining tests to
// ordinary signed volume. No coordinate rounding is used.
function checkSeed() {
  const S=100000n,L=81n*S
  const A=[[0n,0n,0n],[L,0n,0n],[0n,L,0n]], outer=[[0,1,2]]
  function divide(v,d) {
    assert.equal(v%d,0n)
    return v/d
  }
  for(let i=3;i<=6;i++) {
    const [a,b,c]=outer.pop()
    const q=range(3).map(k=>divide(A[a][k]+A[b][k]+A[c][k],3n))
    q[2]-=L*1000n**BigInt(7-i)
    A.push(q)
    outer.push([a,b,i],[a,c,i],[b,c,i])
  }
  const faces=[],copies=[]
  for(const [a,b,c] of outer) {
    const names=[a,b,c]
    for (const [x,y,z] of data.slice(3)) {
      const X=BigInt(x),Y=BigInt(y)
      const q=range(3).map(k=>divide(
        (S-X-Y)*A[a][k]+X*A[b][k]+Y*A[c][k],S))
      q[2]+=BigInt(z)
      names.push(A.length)
      A.push(q)
    }
    copies.push(names)
    faces.push(...F.slice(1).map(t=>t.map(i=>names[i])))
  }
  assert.equal(A.length,88)
  assert.equal(faces.length,171)
  const V=range(A.length)
  function normal(P,a,b,c) {
    const u=P[b].map((x,i)=>x-P[a][i])
    const v=P[c].map((x,i)=>x-P[a][i])
    return [u[1]*v[2]-u[2]*v[1],u[2]*v[0]-u[0]*v[2],u[0]*v[1]-u[1]*v[0]]
  }
  function height(N,U,V) {
    return N[0]*(V[0]-U[0])+N[1]*(V[1]-U[1])+N[2]*(V[2]-U[2])
  }
  const orientation=(P,t)=>normal(P,...t)[2]>0n?1:-1
  const R=10n**30n
  const B=A.map((v,i)=>v.map((x,k)=>R*x+(i<3?0n:BigInt(i)**BigInt(k+1))))
  for(const P of [A,B]) {
    for(const [a,b,c] of faces) {
      const N=normal(P,a,b,c)
      assert.notEqual(N[2],0n)
      for(const i of V)if(i!==a&&i!==b&&i!==c) {
        assert.ok(N[2]*height(N,P[a],P[i])>0n)
      }
    }
    assert.ok(P.slice(3).every(([x,y,h])=>h<0n&&x>0n&&y>0n&&x+y<P[1][0]))
    for(const names of copies)for(const t of subsets(sites,3)) {
      const tri=t.map(i=>names[i])
      assert.notEqual(normal(P,...tri)[2],0n)
      assert.equal(orientation(P,tri),planar(t)*orientation(P,names.slice(0,3)))
    }
  }
  let tests=0
  for(let i=0;i<B.length;i++)for(let j=i+1;j<B.length;j++)for(let k=j+1;k<B.length;k++) {
    const N=normal(B,i,j,k)
    assert.notEqual(N[2],0n)
    tests++
    for(let l=k+1;l<B.length;l++) {
      assert.notEqual(height(N,B[i],B[l]),0n)
      tests++
    }
  }
  assert.equal(tests,89*88*87*86/24)
  console.log('88-site seed: 171 strict lower supports, 9 oriented copies,',
              tests,'noncoplanar quadruples including the apex in the configuration.')
}
checkSeed()
