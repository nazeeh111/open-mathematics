// A second check of the marked word invariant using a smaller state.
// Read the output of emit.py on standard input. Run with Node.js.
import {readFileSync} from 'node:fs'
import assert from 'node:assert/strict'

const lines = readFileSync(0, 'utf8').trim().split(/\r?\n/)
const bits = i => 1n << BigInt(i)

function catalogue(order) {
  // Enumerate subsets of chords, discarding common or interlaced ends.
  const edges = []
  for (let i = 0; i < order.length; i++)
    for (let j = i+1; j < order.length; j++) edges.push([i,j])
  const result = []
  function visit(chosen, start, used) {
    const labels = chosen.map(([u,v]) => [order[u],order[v]].sort().join(''))
    result.push(labels.sort().join(''))
    for (let k = start; k < edges.length; k++) {
      const [a,b] = edges[k]
      const tag = (1 << a) | (1 << b)
      const inside = v => a < v && v < b
      if (used & tag || chosen.some(([u,v]) => inside(u) !== inside(v))) continue
      visit(chosen.concat([[a,b]]), k+1, used | tag)
    }
  }
  visit([], 0, 0)
  return result.sort()
}

// A join is a graph on the labels. Its nonempty components must all
// be open paths with exactly two exterior vertices of degree one.
function join(exterior, ...parts) {
  const answers = new Set()
  function add(i, links) {
    if (i < parts.length) {
      const [ports, choices] = parts[i]
      for (const w of choices) {
        const more = []
        for (let j = 0; j < w.length; j += 2)
          more.push([ports[w[j]],ports[w[j+1]]])
        add(i+1, links.concat(more))
      }
      return
    }
    const graph = new Map()
    function arc(a,b) {
      if (!graph.has(a)) graph.set(a,[])
      graph.get(a).push(b)
    }
    for (const [a,b] of links) {
      arc(a,b)
      arc(b,a)
    }
    const visited = new Set()
    const result = []
    for (const [start] of graph) {
      if (visited.has(start)) continue
      const stack = [start], ends = []
      while (stack.length) {
        const v = stack.pop()
        if (visited.has(v)) continue
        visited.add(v)
        const n = graph.get(v)
        const position = exterior.indexOf(v)
        if (n.length !== (position < 0 ? 2 : 1)) return
        if (position >= 0) ends.push(position)
        stack.push(...n)
      }
      if (ends.length !== 2) return
      result.push(ends.sort().join(''))
    }
    answers.add(result.sort().join(''))
  }
  add(0,[])
  return [...answers]
}

const six = catalogue('012543')
const five = catalogue('02431').slice(1)
const triangle = catalogue('012').slice(1)
const wire = ['', '01']
assert.equal(six.length, 51)
assert.deepEqual(six.slice(1), lines[0].trim().split(/\s+/))
function pack(...parts) {
  return join('ABCDEF', ...parts).reduce((m,w) => {
    const i = six.indexOf(w)
    assert(i >= 0)
    return m | bits(i)
  },0n)
}
function read(row, count) {
  const [n,...values] = lines[row].trim().split(/\s+/).map(BigInt)
  assert(n === BigInt(count) && values.length === count)
  return values
}
const K = read(1,286)
const H = read(2,121)
const J = pack(['AD',wire],['BEx',triangle],['CFx',triangle])
const P = pack(['ADx',triangle],['BEx',triangle],['CF',wire])
const R = pack(['ADBEx',five],['CFx',triangle])
const D = pack(['BCFEu',catalogue('01234').slice(1)],['ADu',triangle])
assert.equal(D,1016477561890354n)
const extra = [
  1688849843486702n, 2247126889266174n, 2181430801072124n, 1882363906752510n,
  1117103813820414n, 2251728946724862n, 2251799813664766n, 1125899873288190n,
  2251799805288446n, 2214416418340862n, 2216615424819198n, 2251799675273214n,
  2243003720630270n, 1125897759358974n, 2251797531983870n, 2249325912522750n,
  2251756864012286n, 2251795518717950n, 2251798739943422n, 2251799813683198n,
  2251799813684734n, 2251799813684990n, 2251799813685242n
]
const arms = [
  1016477561890354n, 2102266198752764n, 1970251688312798n, 1970253970014206n,
  2247126889266174n, 2181431069376382n, 1125899873288188n, 2181430801072124n,
  2093470139285500n, 1688849843486702n, 1970324836843516n, 1882363906752510n,
  1970324568539102n, 2251799675273214n, 1688849859739646n, 1688712421310462n,
  1653665488175102n, 2216615424819198n, 2243003720630270n, 2247367407435774n,
  2249325912522750n, 2249600790428670n, 1117103813820414n, 2251799812635646n,
  2251799805296622n, 2251799805288446n, 2251756864012286n, 2251799746575358n,
  2251797531983870n, 2251799811588094n, 2251799813423102n
]
const selected = m => six.flatMap((_,i) => m & bits(i) ? [i] : [])
const output = (a,b) => pack(['ABCuvw',[a]],['uvwDEF',[b]])
const mult = six.map(a => six.map(b => output(a,b)))
const root = six.map(w => join('ABCDE',['ACuBDv',[w]],['uvE',triangle])
  .reduce((r,t) => r | (1 << five.indexOf(t)),0))
const bridge = six.map(w => pack(['ABuDEv',[w]],['uCx',triangle],['vFx',triangle]))
function columns(m) {
  const use = selected(m)
  return mult.map(row => use.reduce((z,i) => z | row[i],0n))
}
const times = (x,row) => selected(x).reduce((z,i) => z | row[i],0n)

// No opening test in this file. The only state data needed here
// are the weight capped at four, the last flag and the mark.
const letters = [
  [J,1,1,0], [R,1,0,0], [D,2,1,1],
  ...K.map(m => [m,2,0,0]),
  ...H.map(m => [m,3,0,0]),
  ...extra.map(m => [m,2,0,1])
]
const rows = Array.from({length:20}, () => new Set())
const queue = [], suffixes = []
function put(x, weight, end, marker) {
  const row = rows[4*weight + 2*end + marker]
  for (const a of row) if ((x & a) === a) return
  for (const a of row) if ((x & a) === x) row.delete(a)
  row.add(x)
  queue.push([x,weight,end,marker,row])
}
for (const [x,w,f,m] of letters) {
  put(x,w,f,m)
  const col = columns(x)
  suffixes.push([col,w,f,m,f], [columns(times(P,col)),w,f,m,0])
}
for (const [x,w,f,m,row] of queue) {
  if (!row.has(x)) continue
  const used = selected(x)
  for (const [col,c,flag,mark,needs] of suffixes) if (!f || !needs) {
    const z = used.reduce((a,i) => a | col[i],0n)
    put(z,Math.min(4,w+c),flag,m | mark)
  }
}
const marked = [], children = [], closed = []
for (let i = 1; i < 20; i += 2) {
  const weight = i >> 2
  for (const x of rows[i]) {
    marked.push(x)
    if (weight >= 3) children.push(times(x,bridge))
    if (weight >= 4) closed.push(selected(x).reduce((z,j) => z | root[j],0))
  }
}
function minima(values) {
  return new Set(values.filter(x => values.every(a => a === x || (a & x) !== a)))
}
assert.deepEqual(minima(marked),new Set(arms))
assert.deepEqual(minima(children),new Set(extra))
assert(closed.every(x => x === (1<<20)-1))
assert.deepEqual([marked.length,children.length,closed.length],[91,67,29])
console.log('91 marked prefixes, 67 bridges, 29 full roots, 31 arm and 23 bridge minima.')
