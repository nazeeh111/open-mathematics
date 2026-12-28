// Run with node twin8.mjs. No packages or input files required.
import assert from 'node:assert/strict'

// Representatives (U,V,Z,W) lie in the positive chart L = Z + 10W.
const h = [
  [0, 0, 0, 1],
  [1, -4, 0, 1],
  [5, 0, 0, 1],
  [4, 4, -6, 1],
  [3, 2, -5, 1],
  [2, -2, -2, 1],
  [0, 0, 1, 0],
  [0, -1, 7, 0]
].map((v) => v.map(BigInt))
const labels = '01234567'
const weight = h.map((v) => v[2] + 10n * v[3])
assert(weight.every((x) => x > 0n))
function det(M) {
  if (M.length === 1) return M[0][0]
  return M[0].reduce(
    (v, a, j) =>
      v + (j % 2 ? -a : a) * det(M.slice(1).map((row) => row.filter((_, k) => k !== j))),
    0n
  )
}
function choose(s, k) {
  if (k === 0) return ['']
  if (s.length < k) return []
  return [...choose(s.slice(1), k - 1).map((t) => s[0] + t), ...choose(s.slice(1), k)]
}
const determinant = (s) => det([...s].map((i) => h[i]))
const sign = (s) => (determinant(s) > 0n ? 1 : -1)
const sub = (s, t) => [...s].every((x) => t.includes(x))
const intersect = (s, t) => [...s].filter((x) => t.includes(x)).join('')
const canonical = (a) => a.slice().sort().join(' ')
const records = choose(labels, 4)
for (const t of records) assert.notEqual(determinant(t), 0n)
function boundary(s) {
  return choose(s, 3).filter(
    (f) => new Set([...s].filter((i) => !f.includes(i)).map((i) => sign(f + i))).size === 1
  )
}
const Q = boundary(labels.slice(0, 7))
const P = boundary(labels)
assert.equal(canonical(Q), '014 016 034 036 125 126 145 235 236 345')
assert.equal(canonical(P), '014 017 034 036 067 125 127 145 235 236 267 345')
for (const f of choose('012345', 3)) assert.equal(sign(f + '6'), sign(f + '7'))

// In a uniform configuration every circuit has five labels. Cofactor
// signs split them into the two minimal intersecting convex hulls.
const circuits = choose(labels, 5).map((s) => {
  const c = ['', '']
  for (const [i, v] of [...s].entries()) {
    const positive = sign(s.replace(v, '')) === (i % 2 ? -1 : 1)
    c[Number(positive)] += v
  }
  assert.equal(Math.min(...c.map((x) => x.length)), 2)
  return c
})
const compatible = new Map()
for (const a of records)
  for (const b of records) {
    const ok = !circuits.some(([s, t]) => (sub(s, a) && sub(t, b)) || (sub(s, b) && sub(t, a)))
    compatible.set(a + b, ok)
  }
const product = (a) => a.reduce((x, y) => x * y, 1n)
const scale = product(weight)
function volume(t) {
  const d = determinant(t)
  return (d < 0n ? -d : d) * (scale / product([...t].map((i) => weight[i])))
}
const sumVolume = (m) => m.reduce((s, t) => s + volume(t), 0n)
const total = sumVolume(P.filter((f) => !f.includes('0')).map((f) => '0' + f))
function validate(m, faces, vol) {
  assert.equal(new Set(m).size, m.length)
  const incidence = new Map()
  for (const t of m) {
    assert(records.includes(t))
    for (const u of m) assert(compatible.get(t + u))
    for (const f of choose(t, 3)) {
      if (!incidence.has(f)) incidence.set(f, [])
      incidence.get(f).push(sign(f + [...t].find((i) => !f.includes(i))))
    }
  }
  const exposed = []
  for (const [f, sides] of incidence) {
    if (sides.length === 1) exposed.push(f)
    else assert.deepEqual(sides.sort(), [-1, 1])
  }
  assert.equal(canonical(exposed), canonical(faces))
  assert.equal(sumVolume(m), vol)
}

// Pick one as yet uncovered boundary triangle or one open interior
// triangle. Every completion supplies exactly one compatible cell there.
const options = new Map(choose(labels, 3).map((f) => [f, records.filter((t) => sub(f, t))]))
const solutions = []
function fill(m, open) {
  if (!open.size) {
    validate(m, P, total)
    solutions.push(m)
    return
  }
  let best = null
  for (const f of open) {
    const choices = options
      .get(f)
      .filter((t) => !m.includes(t) && m.every((u) => compatible.get(t + u)))
    if (!choices.length) return
    if (best === null || choices.length < best.length) best = choices
  }
  for (const t of best) {
    const newOpen = new Set(open)
    for (const f of choose(t, 3)) if (!newOpen.delete(f)) newOpen.add(f)
    fill([...m, t], newOpen)
  }
}
fill([], new Set(P))
assert.equal(solutions.length, 128)
assert.equal(new Set(solutions.map(canonical)).size, solutions.length)

// Subset search. A requested final vertex must be last. A cycle starts
// at an arbitrary fixed node and checks closure on its final step.
const dual = (m) => m.map((t) => m.flatMap((u, i) => (intersect(t, u).length === 3 ? [i] : [])))
function trace(m, mode) {
  const g = dual(m)
  const place = (f) => m.findIndex((t) => sub(f, t))
  const start = mode === 'marked' ? place('235') : 0
  const end = mode === 'marked' ? place('345') : -1
  assert(m.length < 31, 'The visited set must fit the signed 32-bit mask')
  if (mode === 'marked') assert(start >= 0 && end >= 0)
  const complete = (1 << m.length) - 1
  const failed = new Set()
  function trial(i, used) {
    if (used === complete) return mode === 'cycle' ? g[i].includes(start) : end < 0 || end === i
    if (i === end) return false
    const key = used * m.length + i
    if (failed.has(key)) return false
    for (const j of g[i]) if (!(used & (1 << j)) && trial(j, used | (1 << j))) return true
    failed.add(key)
    return false
  }
  return mode === 'path' ? m.some((_, i) => trial(i, 1 << i)) : trial(start, 1 << start)
}
function cycle(m) {
  assert(m.every((t, i) => intersect(t, m[(i + 1) % m.length]).length === 3))
  assert(sub('235', m[0]) && sub('345', m.at(-1)))
}
const old = '2356 1256 1456 0146 0346 3456'.split(' ')
const added = '0167 1267'.split(' ')
const witness = '2356 1256 1267 0167 0156 0145 0456 0346 3456'.split(' ')
validate(old, Q, total - sumVolume(added))
cycle(old)
validate(witness, P, total)
cycle(witness)
assert(solutions.some((m) => canonical(m) === canonical(witness)))
assert(solutions.some((m) => canonical(m) === canonical([...old, ...added])))

// Independent-set certificates from the ladder proof, with p1=4 and p2=5.
const blocks = new Map([
  ['012', ['A0 B1 A2 s1', [8, 7], [7, 6]]],
  ['01432', ['A0 A1 B2 s1 s4', [10, 9], [9, 8]]],
  ['0152', ['A0 B1 A2 s1', [8, 7], [7, 6]]],
  ['01532', ['A0 B1 B2 s1 s4', [10, 9], [10, 7]]],
  ['015432', ['A0 B1 A1 B2 s1 s5', [12, 10], [11, 9]]],
  ['032', ['B0 A1 B2 s1', [8, 7], [7, 6]]],
  ['0432', ['B0 A1 B2 s3', [8, 7], [7, 6]]]
])
function checkBlock(m, chain) {
  const [names, cycleCount, markedCount] = blocks.get(chain)
  const faces = { A0: '034', A1: '345', A2: '235', B0: '014', B1: '145', B2: '125' }
  for (let step = 1; step < chain.length; step++)
    faces['s' + step] = '67' + chain.slice(step - 1, step + 1)
  const id = (name) => m.findIndex((t) => sub(faces[name], t))
  const I = names.split(' ').map(id)
  assert(I.every((i) => i >= 0) && I.length === new Set(I).size)
  const g = dual(m)
  assert(I.every((i) => g[i].every((j) => !I.includes(j))))
  const marks = [id('A1'), id('A2')]
  for (const marked of [false, true]) {
    const r = (i) => (marked && marks.includes(i) ? 1 : 2)
    const demand = I.reduce((n, i) => n + r(i), 0)
    const capacity = g.reduce(
      (n, row, i) => n + Math.min(r(i), row.filter((j) => I.includes(j)).length),
      0
    )
    assert.deepEqual([demand, capacity], marked ? markedCount : cycleCount)
    assert(demand > capacity)
  }
}
for (let i = 0; i < 4; ++i)
  assert.equal(h[0][i] + 7n * h[5][i], 5n * h[1][i] + 3n * h[4][i] + h[6][i])
const table = Array.from({ length: 6 }, () => [0, 0, 0, 0])
const best = { cycle: Infinity, marked: Infinity }
const rimOrders = []
for (const m of solutions) {
  const off = m.filter((t) => !t.includes('6') && !t.includes('7')).length
  const lost = old.filter((t) => !m.includes(t)).length
  const row = table[off]
  row[0]++
  for (const [j, mode] of ['path', 'cycle', 'marked'].entries()) {
    if (!trace(m, mode)) continue
    row[j + 1]++
    if (mode !== 'path') best[mode] = Math.min(best[mode], lost)
  }
  if (!off) {
    const edges = m.filter((t) => sub('67', t)).map((t) => t.slice(0, 2))
    let chain = '0'
    while (edges.length) {
      const k = edges.findIndex((e) => e.includes(chain.at(-1)))
      assert(k >= 0)
      const next = edges.splice(k, 1)[0].replace(chain.at(-1), '')
      assert(h[next][0] > h[chain.at(-1)][0])
      chain += next
    }
    assert.equal(chain.at(-1), '2')
    checkBlock(m, chain)
    rimOrders.push(chain)
  }
}
assert.deepEqual(table, [
  [7, 7, 0, 0],
  [25, 25, 15, 4],
  [32, 32, 24, 7],
  [30, 30, 18, 9],
  [25, 25, 10, 4],
  [9, 9, 1, 0]
])
assert.deepEqual(best, { cycle: 2, marked: 2 })
assert.equal(canonical(rimOrders), '012 01432 0152 01532 015432 032 0432')
const maxCells = Math.max(...solutions.map((m) => m.length))
assert.equal(maxCells, 13)
console.log(
  JSON.stringify(
    {
      generalPosition: records.length,
      meshes: solutions.length,
      maxCells,
      columns: ['meshes', 'path', 'cycle', 'marked'],
      byCellsMissingBothApices: table,
      minimumOldCellsLost: best,
      chains: rimOrders.sort(),
      old,
      witness
    },
    null,
    2
  )
)
