// Run with Node.js. The optional --json flag adds coordinates and witnesses.
// A label is an integer, a simplex an array of labels. Row permutations
// matter to determinants but not to the key identifying a simplex.
import assert from 'node:assert/strict'
import { argv } from 'node:process'

const cases = [
  { r: 2, k: 0, links: 7 },
  { r: 4, k: 0, links: 11 },
  { r: 2, k: 1, links: 16 },
  { r: 6, k: 0, links: 15 },
  { r: 4, k: 1, links: 20 },
  { r: 2, k: 2, links: 43 },
  { r: 8, k: 0, links: 19 },
  { r: 6, k: 1, links: 24 },
  { r: 4, k: 2, links: 47 },
  { r: 2, k: 3, links: 124 },
  { r: 6, k: 2, links: 51 },
  // Two other choices from the companion experiments. These do not
  // follow the recurrence for successive expansions at u',v,w.
  { r: 2, variant: 'hexagon', links: 27 },
  { r: 2, variant: 'other-face', links: 38 }
]

function subsets(a, k) {
  if (k === 0) return [[]]
  if (a.length < k) return []
  const tail = a.slice(1)
  return [...subsets(tail, k - 1).map((t) => [a[0], ...t]), ...subsets(tail, k)]
}
const sorted = (t) => t.slice().sort((a, b) => a - b)
const key = (t) => sorted(t).join(',')
const same = (s, t) => s.map(key).sort().join(' ') === t.map(key).sort().join(' ')
const has = (s, t) => s.every((x) => t.includes(x))
const common = (s, t) => s.filter((x) => t.includes(x))
const product = (t) => t.reduce((x, y) => x * y, 1n)
function det(M) {
  if (M.length === 1) return M[0][0]
  return M[0].reduce(
    (v, a, j) =>
      v + (j % 2 ? -a : a) * det(M.slice(1).map((row) => row.filter((_, k) => j !== k))),
    0n
  )
}

// Determine a set of rays exactly. The small perturbations split
// coplanarities. No decision later in the test uses a tolerance.
function example({ r, k, variant }) {
  const p = [0, 4, 5, ...Array.from({ length: r - 2 }, (_, i) => 8 + i), 2]
  const h = [
    [0, 0, 0, 1],
    [1, -4, 0, 1],
    [5, 0, 0, 1],
    [4, 4, -6, 1],
    [3, 2, -5, 1],
    [2, -2, -2, 1],
    [0, 0, 1, 0],
    [0, -1, 7, 0]
  ].map((t) => t.map(BigInt))
  const perturb = (t, scale, i) =>
    t.map((a, j) => a * scale + (j === 3 ? 0n : BigInt(i) ** BigInt(j + 1)))
  if (r > 2) {
    const D = 1000n,
      D2 = D * D
    h[0] = [0n, 0n, 1n, 1n]
    h[1] = [D2, -D2, 1n, D2]
    h[2] = [3n, 0n, 1n, 1n]
    h[3] = [2n * D2, D2, 1n, D2]
    for (let i = 1; i <= r; i++) {
      const s = BigInt(2 * i - r - 1),
        sign = i % 2 ? 1n : -1n
      const t = [2n * D * (3n * D + s + 2n * sign), 8n * D * sign, s * s, 4n * D2]
      h[p[i]] = perturb(t, 10n ** 10n, p[i] + 1)
    }
  }
  if (r > 2 || k || variant) h[7][2] = 10n ** 180n

  const A = p.slice(1).map((v, i) => [3, p[i], v])
  const B = p.slice(1).map((v, i) => [1, p[i], v])
  let patch = [A[0]]
  const steps = []
  function oct(u, v, w, scale, den) {
    // Normalize all three W coordinates to a common value D.
    const base = [u, v, w],
      b = base.map((i) => h[i])
    const D = product(b.map((t) => t[3]))
    const q = b.map((t) => t.map((a) => a * (D / t[3])))
    const S = q[0].map((a, i) => den * (20n * a + 2n * q[1][i] + 2n * q[2][i]) - D * h[6][i])
    const first = h.length
    for (let j = 0; j < 3; j++) {
      const t = S.map((a, i) => a - (j === 2 ? den / 2n : den) * q[j][i])
      h.push(perturb(t, scale, h.length - 7))
    }
    assert(patch.some((f) => has(f, base)))
    patch = patch.filter((f) => !has(f, base))
    for (let mask = 1; mask <= 7; mask++)
      patch.push(base.map((x, j) => (mask & (1 << j) ? first + j : x)))
    steps.push({ base, opposite: [first, first + 1, first + 2] })
    return first
  }
  if (variant === 'hexagon') {
    // A hexagonal bipyramid with edge 34 on the equator.
    for (const point of [
      [-1, 1, 0],
      [-1, 0, 0],
      [0, -1, 0],
      [1, -1, 0],
      [0, 0, -1]
    ]) {
      const [x, y, z] = point.map(BigInt)
      const l = 1n - x - y - z
      const t = h[0].map(
        (a, i) =>
          100n * ((z + 20n * l) * a + (x + 2n * l) * h[3][i] + (y + 2n * l) * h[4][i]) -
          l * h[6][i]
      )
      h.push(perturb(t, 1000000n, h.length - 7))
    }
    const rim = [3, 4, 8, 9, 10, 11]
    patch = rim.flatMap((v, i) => [0, 12].map((a) => [a, v, rim[(i + 1) % 6]])).slice(1)
  } else if (variant === 'other-face') {
    oct(0, 4, 3, 1000000n, 100n)
    oct(10, 4, 8, 10n ** 8n, 10n ** 8n)
  } else {
    assert([0, 1, 2, 3].includes(k))
    let u = 0
    if (k >= 1) u = oct(u, 4, 3, 1000000n, r === 2 ? 100n : 10n ** 8n)
    if (k >= 2) u = oct(u, 4, 3, 10n ** 8n, r === 2 ? 10n ** 8n : 10n ** 16n)
    if (k === 3) oct(u, 4, 3, 10n ** 12n, 10n ** 16n)
  }
  return { p, h, A, B, patch, steps }
}

// A residual degree is the number of incident edges still to be chosen.
// Exhaust every choice for one unsatisfied node, then remove that node.
function possible(graph, marks) {
  function visit(need) {
    let v = -1,
      choices
    for (const [i, degree] of need.entries()) {
      if (!degree) continue
      const free = graph[i].filter((j) => need[j] > 0)
      if (free.length < degree) return false
      const sets = subsets(free, degree)
      if (v < 0 || sets.length < choices.length) {
        v = i
        choices = sets
      }
    }
    if (v < 0) return true
    return choices.some((set) => {
      const next = need.slice()
      next[v] = 0
      for (const j of set) next[j]--
      return visit(next)
    })
  }
  return visit(graph.map((_, i) => (marks.includes(i) ? 1 : 2)))
}

function check(spec) {
  const { r, k, variant } = spec
  const { p, h, A, B, patch, steps } = example(spec)
  const n = h.length,
    ids = h.map((_, i) => i)
  if (!variant) assert.equal(n, 6 + r + 3 * k)
  const weight = h.map((t) => t[2] + 10n * t[3])
  assert(weight.every((w) => w > 0n))
  const raw = (t) => det(t.map((i) => h[i]))
  const signed = (t) => (raw(t) > 0n ? 1 : -1)
  const volume = (t) => {
    const d = raw(t)
    return (d < 0n ? -d : d) * product(ids.filter((i) => !t.includes(i)).map((i) => weight[i]))
  }
  const quad = subsets(ids, 4)
  for (const t of quad) assert.notEqual(raw(t), 0n)
  for (const t of subsets(
    ids.filter((i) => i !== 6 && i !== 7),
    3
  ))
    assert.equal(signed([...t, 6]), signed([...t, 7]))
  // The two vertices of the new edge are on one side of the
  // signed circuit, the three vertices of the old face on the other.
  const support = [0, p[2], 1, p[1], 6]
  const circuit = support.map(
    (_, j) => (j % 2 ? -1 : 1) * signed(support.filter((_, i) => i !== j))
  )
  assert.equal(circuit[0], circuit[1])
  assert(circuit.slice(2).every((s) => s === -circuit[0]))
  const before = (i, j) => h[i][0] * h[j][3] < h[j][0] * h[i][3]
  const increasing = (seq) => seq.slice(1).every((v, i) => before(seq[i], v))
  const order = [0, 1]
  for (let i = 2; i <= r; i += 2) order.push(p[i], p[i - 1])
  assert(increasing([...order, 3, 2]))
  for (let i = r + 6; i < n; i++) assert(increasing([0, i, p[1]]))
  for (const {
    base: [u, v, w],
    opposite: [a, b, c]
  } of steps) {
    const alternate = variant === 'other-face' && u === 10
    assert(increasing(alternate ? [u, w, b, c, a, v] : [u, b, c, a, v, w]))
  }
  if (variant === 'hexagon') assert(increasing([0, 9, 10, 8, 12, 11, 1, 5, 4, 3, 2]))

  function boundary(V) {
    return subsets(V, 3).filter(
      (f) => new Set(V.filter((i) => !f.includes(i)).map((i) => signed([...f, i]))).size === 1
    )
  }
  const P = boundary(ids),
    Q = boundary(ids.filter((i) => i !== 7))
  const disk = [...patch, ...A.slice(1), ...B]
  assert(same(Q, [...disk, [0, 1, 6], [1, 2, 6], [2, 3, 6], [0, 3, 6]]))
  assert(same(P, [...disk, [0, 1, 7], [1, 2, 7], [2, 3, 6], [0, 3, 6], [0, 6, 7], [2, 6, 7]]))
  for (const faces of [P, Q])
    for (const i of ids)
      if (i !== 7 || faces === P) assert(faces.filter((t) => t.includes(i)).length >= 4)

  // Nonzero determinants and cancellation of all internal triangles
  // certify a filling by the oriented-boundary argument in the paper.
  function validate(m, faces) {
    assert.equal(m.length, new Set(m.map(key)).size)
    const inc = new Map()
    for (const t of m) {
      assert.equal(new Set(t).size, 4)
      for (const f of subsets(t, 3)) {
        const label = key(f),
          x = t.find((i) => !f.includes(i))
        if (!inc.has(label)) inc.set(label, [])
        inc.get(label).push(signed([...sorted(f), x]))
      }
    }
    const exposed = []
    for (const [label, sides] of inc)
      if (sides.length === 1) exposed.push(label.split(',').map(Number))
      else assert.deepEqual(sides.sort(), [-1, 1])
    assert(same(exposed, faces))
    assert.equal(
      m.reduce((z, t) => z + volume(t), 0n),
      faces.filter((f) => !f.includes(0)).reduce((z, f) => z + volume([0, ...f]), 0n)
    )
  }
  function cycle(m) {
    assert(m.every((t, i) => common(t, m[(i + 1) % m.length]).length === 3))
    assert(has(A[r], m[0]) && has(A[r - 1], m.at(-1)))
  }
  const last = patch.find((t) => has([3, p[1]], t))
  function through(order) {
    if (order.at(-1) === last) return order.length === patch.length ? order : null
    for (const t of patch)
      if (!order.includes(t) && common(order.at(-1), t).length === 2) {
        const full = through([...order, t])
        if (full) return full
      }
    return null
  }
  const lift = (t) => [...t, 6]
  const patchOrder = through([patch.find((t) => has([0, p[1]], t))])
  assert(patchOrder)
  const expanded = patchOrder.map(lift)
  const old = [
    lift(A[r]),
    ...B.slice().reverse().map(lift),
    ...expanded,
    ...A.slice(1, r).map(lift)
  ]
  const fixed = [
    lift(A[r]),
    lift(B[r]),
    [1, 2, 6, 7],
    [0, 1, 6, 7],
    [0, 1, p[2], 6],
    [0, 1, p[1], p[2]],
    [0, p[1], p[2], 6],
    ...expanded,
    lift(A[1])
  ]
  for (let i = 2; i < r; i += 2) fixed.push(...[A[i], B[i], B[i + 1], A[i + 1]].map(lift))
  validate(old, Q)
  validate([...old, [1, 2, 6, 7], [0, 1, 6, 7]], P)
  validate(fixed, P)
  cycle(old)
  cycle(fixed)
  assert.equal(fixed.filter((t) => !t.includes(6) && !t.includes(7)).length, 1)
  assert.equal(old.filter((t) => !fixed.some((u) => key(u) === key(t))).length, 2)

  const neighbors = ids.map((i) =>
    [...new Set(disk.filter((t) => t.includes(i)).flat())].filter((j) => before(i, j))
  )
  const paths = []
  function extend(seq) {
    const i = seq.at(-1)
    if (i === 2) {
      paths.push(seq)
      return
    }
    for (const j of neighbors[i]) extend([...seq, j])
  }
  extend([0])
  assert.equal(new Set(paths.map((p) => p.join(','))).size, paths.length)
  assert.equal(paths.length, spec.links)
  if (!variant) assert.equal(paths.length, 2 * r + 3 + (9 * (3 ** k - 1)) / 2)
  const marks = [disk.indexOf(A[r]), disk.indexOf(A[r - 1])]
  assert(marks.every((i) => i >= 0))
  const outside = new Map([
    ['0,1', 7],
    ['1,2', 7],
    ['0,3', 6],
    ['2,3', 6]
  ])
  for (const path of paths) {
    const sides = path.slice(1).map((j, i) => [path[i], j])
    const seams = new Set(sides.map(key))
    const tag = disk.map(() => null)
    const queue = []
    function cross(i, e, pole) {
      const v = seams.has(key(e)) ? 13 - pole : pole
      if (tag[i] === null) {
        queue.push(i)
        tag[i] = v
      } else assert.equal(tag[i], v)
    }
    for (const [i, t] of disk.entries())
      for (const e of subsets(t, 2)) if (outside.has(key(e))) cross(i, e, outside.get(key(e)))
    for (const i of queue)
      for (const [j, t] of disk.entries()) {
        const e = common(disk[i], t)
        if (e.length === 2) cross(j, e, tag[i])
      }
    assert(!tag.includes(null))
    const cells = [...disk.map((t, i) => [...t, tag[i]]), ...sides.map((e) => [...e, 6, 7])]
    validate(cells, P)
    const graph = cells.map((t) =>
      cells.flatMap((v, j) => (common(v, t).length === 3 ? [j] : []))
    )
    assert.equal(possible(graph, []), false)
    assert.equal(possible(graph, marks), false)
  }
  const summary = {
    n,
    r,
    k,
    variant,
    determinants: quad.length,
    old: old.length,
    afterFlip: fixed.length,
    links: paths.length,
    excludedDemands: 2 * paths.length
  }
  return argv.includes('--json')
    ? { summary, representatives: h.map((t) => t.map(String)), P, Q, old, fixed, paths }
    : summary
}
console.log(JSON.stringify(cases.map(check), null, 2))
